CC := gcc
DEBUG_FLAGS := -g
C_FLAGS := -std=c99 -Werror -Wextra -Wpedantic 
RELEASE_FLAGS := -DBRELEASE

debug:
	$(CC) -o logger.o $(C_FLAGS) $(DEBUG_FLAGS) -c logger.c
	$(CC) -o mm_debug.out $(C_FLAGS) $(DEBUG_FLAGS) test.c logger.o 
	rm -f logger.o

release:
	$(CC) -o logger.o $(C_FLAGS) $(RELEASE_FLAGS) -c logger.c
	$(CC) -o mm.out $(C_FLAGS) $(RELEASE_FLAGS) test.c logger.o
	rm -f logger.o

deferred: 
	$(CC) -o logger.o $(C_FLAGS) $(DEBUG_FLAGS) -c logger.c
	$(CC) -o def_free_test.out $(C_FLAGS) $(DEBUG_FLAGS) deferred_free_test.c logger.o
	rm -f logger.o

clean:
	rm -f def_free_test.out mm_debug.out mm.out
