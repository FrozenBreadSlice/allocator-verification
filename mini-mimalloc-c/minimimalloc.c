#include "simplemimalloc.h"

/* Utilities: 
    alignment calculations, etc
*/

internal void *mm_align_up_ptr (void *p, size_t alignment) {
    return (void*)(((uintptr_t)p + (alignment - 1)) & ~(alignment - 1));
}

internal size_t mm_align_up_size (size_t size, size_t alignment) {
    return (size + (alignment - 1)) & ~ (alignment - 1);
}

//page meta data is in segment, segment is 4Mb alinged so:
internal mm_segment_t *mm_page_to_segment (void *in_segment) {
    return (mm_segment_t*)((uintptr_t)in_segment & ~(SM_SEGMENT_SIZE - 1));
}

internal size_t mm_os_page_size(void) {
  local_persist size_t page_size = 0;
  if (page_size == 0) {
    long result = sysconf(_SC_PAGESIZE);
    page_size = (result > 0 ? (size_t)result : 4096);
  }
  return page_size;
}

/* Utilities data structures: 
    queue, list, binning
*/

//for freelists in pages &page->free and &page->local_free
internal void mm_block_push_front (mm_block_t **head, mm_block_t *new) {
    new->next = *head;
    *head = new;
}

mm_block_t *mm_block_pop_front (mm_block_t **head) {
    if (*head == NULL) return NULL;
    mm_block_t *popped = *head;
    *head = (*head)->next;
    popped->next = NULL;
    return popped;
}

//for segment list in heap->first
void mm_segment_push_front (mm_segment_t **head, mm_segment_t *new) {
    new->next = *head;
    *head = new;
}

//for page queues and full list in heap
u8 mm_bin (size_t size) {
    if (size > BLOCK_SIZES[SM_N_SIZE_CLASSES - 1]) return SM_N_SIZE_CLASSES;
    u8 bin = 0; 
    for (int i = 0; i < SM_N_SIZE_CLASSES; i++) {
        if (size < BLOCK_SIZES[i]) break;
        bin++;
    }
    return bin;
}

ssize_t mm_bin_to_size (u8 bin) {
    if (bin >= SM_N_SIZE_CLASSES) return -1;
    return BLOCK_SIZES[bin];
}

void mm_page_queue_enqueue (mm_page_queue_t *queue, mm_page_t *page_md) { 
    page_md->next = queue->first;
    page_md->prev = NULL;
    if (queue->first) {
        queue->first->prev = page_md;
        queue->first = page_md;
    } else {
        queue->first = page_md; 
        queue->last = page_md;
    }
}

//NOTE: for full list we need arbitrary removal, so not a queue
void mm_full_list_remove (mm_full_list_t *list, mm_page_t *page_md) {
    if (page_md->prev != NULL) page_md->prev->next = page_md->next;
    if (page_md->next != NULL) page_md->next->prev = page_md->prev;
    if (page_md == list->last) list->last = page_md->prev;
    if (page_md == list->first) list->first = page_md->next;
    page_md->next = NULL;
    page_md->prev = NULL;
}

//NOTE: we implement it in terms of arbitary removal for now
mm_page_t *mm_page_queue_dequeue (mm_page_queue_t *queue) {
    mm_page_t *last = queue->last;
    mm_full_list_remove(queue, last);
    return last;
}


/* OS: 
    the slow os allocation operations
*/

internal bool mm_munmap(void* addr, size_t size) {
    if (!addr || size == 0) return true;
    bool err = (munmap(addr, size) == -1);
    if (err) {
        SMWARN("munmap failed: %s, addr 0x%8li, size %lu\n", 
                strerror(errno), (size_t)addr, size);
        return false;
    } 
    return true;
}

internal void* mm_mmap(void* addr, size_t size) {
    if (size == 0) return NULL;
    //for this process, not backed by file and 0 initilaized
    int flags = MAP_PRIVATE | MAP_ANONYMOUS;
    //read and write only
    int pflags = PROT_READ | PROT_WRITE;
    void* p = mmap(addr, size, pflags, flags, -1, 0);
    if (p == MAP_FAILED) p = NULL;
    if (addr && p != addr) {
        mm_munmap(p, size);
        p = NULL;
    }
    SMASSERT(!p || (!addr && p != addr) || (addr && p == addr));
    return p;
}

//Slow but guaranteed way to allocated aligned memory
//by over-allocating and then reallocating at a fixed aligned
//address that should be available then.
internal void *mm_os_alloc_aligned(size_t size, size_t alignment) {
    size_t alloc_size = size + alignment;
    SMASSERT(alloc_size >= size); 
    if (alloc_size < size) return NULL;

    //allocate a chunk that includes the alignment
    void* p = mm_mmap(NULL, alloc_size);
    if (!p) return NULL;
    //create an aligned pointer in the allocated area
    void* aligned_p = mm_align_up_ptr(p, alignment);
    SMASSERT(aligned_p);
    //we selectively unmap parts around the over-allocated area.
    size_t pre_size = (uint8_t*)aligned_p - (uint8_t*)p;
    size_t mid_size = mm_align_up_size(size, mm_os_page_size());
    size_t post_size = alloc_size - pre_size - mid_size;
    if (pre_size > 0)  mm_munmap(p, pre_size);
    if (post_size > 0) mm_munmap((uint8_t*)aligned_p + mid_size, post_size);
    SMASSERT(((uintptr_t)aligned_p) % alignment == 0);
    return aligned_p;
}

/* Page
    utilities, alloc and free 
*/ 

internal bool mm_page_is_first_of_segment (mm_segment_t *segment, mm_page_t *page_md) {
    SMASSERT(segment && page_md)
    return &segment->pages[0] == page_md; 
}

internal bool mm_page_init (mm_heap_t *heap, mm_page_t *page_md, size_t block_size, size_t idx) {
    page_md->segment_idx = idx; //mi_page_init doesn't set this one, for some reason 
    page_md->in_full = false;
    page_md->capacity = 0;
    
    //first page is smaller since we fit the segment data in there, see _mi_segment_page_start, mi_page_init 
    mm_segment_t *segment = mm_page_to_segment(page_md); 
    if (!segment) return false;
    if (mm_page_is_first_of_segment(segment, page_md)) {
        page_md->reserved = (SM_PAGE_SIZE - segment->info_size) / block_size;
    } else {
        page_md->reserved = SM_PAGE_SIZE / block_size;
    }
    
    page_md->free = NULL;
    page_md->local_free = NULL;
    page_md->block_size = block_size;
    page_md->heap = heap;
    return true;
}

//find actual page start from the (mm_page_t page_md) meta data
//the first page is smaller, since its beginning is taken up by 
internal void *mm_page_start (mm_segment_t *segment, mm_page_t *page_md) {
    if (mm_page_is_first_of_segment(segment, page_md)) {
        return ((u8*)segment + segment->info_size);
    }
    return (void*)((u8*)segment + page_md->segment_idx * SM_PAGE_SIZE);
}

//this funtion initalizes freelist nodes on demand
internal void mm_page_extend_free (mm_page_t *page_md) {
    if (!page_md) return;
    SMASSERT(page_md->capacity <= page_md->reserved);

    if (page_md->capacity == page_md->reserved) return;
    //mimalloc does something different, not exponential like this
    size_t extend = page_md->capacity < 1 ? 1 : page_md->capacity;
    if (page_md->capacity + extend > page_md->reserved) {
        extend = page_md->reserved - page_md->capacity; 
    }
    //we need start of actual page, first page is special case :|
    void *page = mm_page_start(mm_page_to_segment(page_md), page_md);
    //now we need to go until after our current capacity
    u8 *start = (u8*)page + page_md->capacity * page_md->block_size;
    for (size_t i = 0; i < extend; i++) {
        mm_block_t *block = (mm_block_t*)(start + i * page_md->block_size);
        mm_block_push_front(&page_md->free, block);
    }
    page_md->capacity += extend;
}

//_mi_page_unfull
internal void mm_page_to_class (mm_page_t *page_md) {
    SMASSERT(page_md->in_full)
    mm_heap_t *heap = page_md->heap; 

    //calculate queue from heap and page
    mm_page_queue_t *toq = &heap->page_qs[mm_bin(page_md->block_size)]; 
    
    //remove from full_list add to toq 
    mm_full_list_remove(&heap->full_list, page_md); 
    page_md->in_full = false;
    mm_page_queue_enqueue(toq, page_md);
}

internal void mm_page_to_full (mm_page_queue_t *queue) {
    mm_page_t *page_md = mm_page_queue_dequeue(queue); 
    mm_heap_t *heap = page_md->heap; 
    SMASSERT(!page_md->in_full)

    mm_page_queue_enqueue(&heap->full_list, page_md);
    page_md->in_full = true;
}

internal mm_block_t *mm_page_alloc (mm_page_t *page) {
    //1. find free block in page
    mm_block_t *block = mm_block_pop_front(&page->free);
    if (block) { 
        SMDEBUG("Found block in page freelist\n")
        return block;
    }

    //2. try to collect freed blocks, page->free_local to page->free
    //NOTE: in mimalloc this is basically done mm_page_free_collect(page) but also with the thread_free list
    //  the two freelists are redundant, since page allocation always does this, so 
    //  1 and 2 are equivalent to 1 where you have a single freelist 
    //  however if one extends the implementation with a cache that only does 1 it becomes meaningful
    page->free = page->local_free;
    page->local_free = NULL;
    block = mm_block_pop_front(&page->free);
    if (block) {
        SMDEBUG("Found block in page after swapping free and free_local\n");
        return block;
    }

    //3. try extending page, page->free is initialized on demand
    mm_page_extend_free(page);
    block = mm_block_pop_front(&page->free);
    if (block) SMDEBUG("Found block in page after page extending\n");

    return block;
}

internal void mm_page_free (mm_page_t *page, void *ptr) {
    mm_block_push_front(&page->local_free, (mm_block_t*)ptr);
}

/* Segment 
    new, init, alloc
*/

internal mm_segment_t *mm_segment_new () {
    //NOTE: in real implementeation both are SM_SEGMENT_SIZE, but this is better for testing
    return mm_os_alloc_aligned(SM_PAGE_SIZE * SM_N_PAGES_PER_SEGMENT, SM_SEGMENT_SIZE); 
}

internal void mm_segment_init (mm_heap_t *heap, mm_segment_t *segment) {
    size_t info_size = mm_align_up_size(sizeof(mm_segment_t), MAX_ALIGN);
    segment->info_size = info_size; 
    segment->used = 0;
    mm_segment_push_front(&heap->first, segment);
    //NOTE: pages are initialzed when they are needed! (see mm_heap_malloc)
}

internal mm_block_t *mm_segment_alloc (mm_heap_t *heap, u8 bin) {
    mm_page_t *page = NULL;
    mm_block_t *block = NULL;
    mm_page_queue_t *queue = &heap->page_qs[bin];

    //1. try allocating page from non-full segments
    //NOTE: a simple way to do segment allocation not what mimalloc does (I think)
    SMDEBUG("Could not find block, looking for segments\n")
    mm_segment_t *segment = heap->first;
    while (segment) {
        if (segment->used < SM_N_PAGES_PER_SEGMENT) {
            SMDEBUG("Found segment with available page\n")
            page = &segment->pages[segment->used];
            segment->used++;
            break;
        }
        segment = segment->next;
    }

    if (page) {
        SMDEBUG("Enqueueing new page, initializing it, page extending it and getting a block from it\n")
        mm_page_init(heap, page, mm_bin_to_size(bin), segment->used - 1);
        mm_page_queue_enqueue(queue, page);
        mm_page_extend_free(page);
        block = mm_block_pop_front(&page->free);
        if (block) return block;
    }

    //3. allocate a new segment and get a page and allocate a block
    SMDEBUG("OS allocating new segment\n")
    segment = mm_segment_new(); 
    if (!segment) {
        SMDEBUG("Could not OS allocate segment, mm_malloc failed\n")
        return NULL;
    }
    mm_segment_init(heap, segment);
    page = &segment->pages[segment->used];
    segment->used++;

    if (page) {
        SMDEBUG("Enqueueing new page, initializing it, page extending it and getting a block from it\n")
        mm_page_init(heap, page, mm_bin_to_size(bin), segment->used - 1);
        mm_page_queue_enqueue(queue, page);
        mm_page_extend_free(page);
        block = mm_block_pop_front(&page->free);
    }

    return block; 
}

/* Heap
    alloc and deferred free
*/

internal mm_deferred_free_fun *deferred_free = NULL;
internal void *arg = NULL;

//NOTE: mimalloc also maintains a heartbeat, which we ignore
internal void mm_deferred_free (mm_heap_t* heap, bool force) {
    if (deferred_free != NULL) {
        deferred_free(force, 0, arg);
    }
}

void mm_register_deferred_free (mm_deferred_free_fun* fn, void *arg) {
    deferred_free = fn;
    arg = arg;
}

internal mm_block_t *mm_queue_alloc (mm_page_queue_t *queue) {
    mm_page_t *page = queue->last;
    mm_block_t *block = NULL;

    while (page) {
        SMDEBUG("Found page in queue\n")

        if ((block = mm_page_alloc(page))) break; 

        //3. page is full: move to full, so alloc from queue remains fast 
        SMDEBUG("Page is full, removing from queue, adding to full bin\n")
        //TODO(Ben): arguably just pass full list, you can get it from page but more work 
        mm_page_to_full(queue); 

        page = queue->last;
    }

    return block;
}

internal void *mm_heap_alloc (mm_heap_t *heap, size_t size) {
    u8 bin = mm_bin(size);
    if (bin >= SM_N_SIZE_CLASSES) return false; 
    mm_page_queue_t *queue = &heap->page_qs[bin];

    //NOTE: mimalloc has a cache lookup before doing deferred freeing
    //  this function is spiritually the _mi_malloc_generic function (mimalloc v1.0.0)
    mm_deferred_free(heap, false);
    mm_block_t *block = mm_queue_alloc(queue);
        
    return block ? block : mm_segment_alloc(heap, bin);
}


/* Minimimalloc: 
    alloc and free
*/

void *mm_malloc (size_t size) {
    SMDEBUG("New mm_malloc call:\n")
    return mm_heap_alloc(&global_heap, size);
}

void mm_free (void *ptr) {
    mm_segment_t *segment = mm_page_to_segment(ptr); 
    uintptr_t res = (uintptr_t)ptr - (uintptr_t)segment;
    size_t page_idx = res / SM_PAGE_SIZE;
    mm_page_t *page_md = &segment->pages[page_idx];
    if (page_md->in_full) { 
        SMDEBUG("Returning previously full page to size class bin\n") 
        mm_page_to_class(page_md);  
    }
    mm_page_free(page_md, ptr);
}
