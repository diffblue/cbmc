#include <assert.h>
#include <stdint.h>
#include <stdlib.h>

// The same pattern as field-sensitivity18, with a pointer member: the records
// are written by advancing a pointer by an element size that is not a
// compile-time constant, and the pointers stored in them must keep their
// targets.
struct recordt
{
  int *ptr;
  uint32_t status;
  uint16_t length;
};

#define ENTRIES 64

extern unsigned element_size;
int a;
int *freed;

int main(void)
{
  struct recordt *records = malloc(ENTRIES * sizeof(struct recordt));
  __CPROVER_assume(records != NULL);
  __CPROVER_assume(element_size == sizeof(struct recordt));
  freed = malloc(sizeof(int));
  __CPROVER_assume(freed != NULL);
  *freed = 2;
  free(freed);
  a = 1;
  _Bool choice;

  for(unsigned i = 0; i < 4; ++i)
  {
    struct recordt *r = (struct recordt *)((char *)records + i * element_size);
    r->ptr = (i == 2 && choice) ? freed : &a;
    r->status = i;
    r->length = 7;
  }

  struct recordt *third =
    (struct recordt *)((char *)records + 2 * element_size);
  assert(third->ptr == &a || third->ptr == freed);
  assert(third->ptr == &a);
  assert(third->status == 2);
  assert(*records[1].ptr == 1);
  assert(records[1].length == 7);
  assert(records[1].length == 8);
  // Last, as properties after a failed pointer check are reported UNKNOWN.
  int value = *third->ptr;
  (void)value;

  return 0;
}
