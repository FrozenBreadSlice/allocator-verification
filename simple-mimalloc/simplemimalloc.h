#ifndef MINIMIMALLOC_H
#define MINIMIMALLOC_H

#include "defs.h"
#include "logger.h"
#include "assert.h"
#include <errno.h>    //errno
#include <sys/mman.h> //munmap, mmap
#include <string.h>   //strerror

/* Minimimalloc (based on mimalloc v1.0.0)
    mimalloc v1.0.0: https://github.com/microsoft/mimalloc/releases/tag/v1.0.0 
    High level design 
    - heap & segments -> pages -> blocks
    - heap manages pages and size classes/bins
        heap also holds the list of allocated segments
        for slow alloc
    - segments are large blocks of memory with metadata
    - pages are smaller units 
        free list sharding, local free list per page 
    - blocks are smallest unit and given to user
*/

#define SM_SEGMENT_SIZE (4 * 1024 * 1024)
#define SM_PAGE_SIZE (64 * 1024) 

#define SM_N_PAGES_PER_SEGMENT 2 

#define SM_N_SIZE_CLASSES 2
size_t BLOCK_SIZES[SM_N_SIZE_CLASSES] = {512, 1024};

#define MAX_ALIGN 64 

struct mm_heap_t; 

/* Block
    just a node for (intrusive) freelists
*/
typedef struct mm_block_s {
    struct mm_block_s *next; 
} mm_block_t;

/* Page meta data */
typedef struct mm_page_t {
    u8 segment_idx;         //index in meta data pages array in segment
    bool in_full;           //page is in full bin
    u16 capacity;           //number for blocks commited (to freelist)
    u16 reserved;           //total number of blocks in this page
    mm_block_t* free;       //free-list blocks, allocation (thread-local)
    mm_block_t* local_free; //free-list blocks, freeing (thread-local)
    size_t block_size;      //size of blocks
    struct mm_heap_t *heap; //pointer to heap (for full -> free enqueueing)
    struct mm_page_t *next;
    struct mm_page_t *prev;
} mm_page_t;

/* Segment */
typedef struct mm_segment_t {
    struct mm_segment_t *next;
    size_t used;      //count of pages in use 
    size_t info_size; //space used for segment meta data + alignment
    //NOTE: In real implementaiton this is the 'struct' ends in array
    //  trick (instead of putting it after), so indexing with segment_idx 
    //  is possible, you have 3 sizes of pages, so you don't statically know the size
    //  we have one page size, but you kind of want a variable size for larger allocation 
    mm_page_t pages[SM_N_PAGES_PER_SEGMENT]; 
} mm_segment_t;

typedef struct {
    mm_page_t *first;
    mm_page_t *last;
    size_t block_size;
} mm_page_queue_t;

typedef mm_page_queue_t mm_full_list_t;

/* Heap */
typedef struct mm_heap_t {
    mm_segment_t *first;
    mm_page_queue_t page_qs[SM_N_SIZE_CLASSES]; 
    mm_full_list_t full_list;
} mm_heap_t;

typedef void (mm_deferred_free_fun)(bool force, unsigned long long heartbeat, void *arg);

void mm_register_deferred_free (mm_deferred_free_fun *fn, void *arg);

mm_heap_t global_heap = {0};

void *mm_malloc (size_t size);

void mm_free (void *ptr);

#endif //MINIMIMALLOC_H
