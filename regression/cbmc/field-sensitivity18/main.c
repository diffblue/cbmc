#include <assert.h>
#include <stdint.h>
#include <stdlib.h>

// An array of records that a producer fills in by advancing a pointer by an
// element size that is not a compile-time constant. Each write is a byte
// update of the whole array at an offset that is not constant, and so field
// sensitivity cannot take the assigned value apart field by field.
struct recordt
{
  uint32_t status;
  uint16_t length;
  uint16_t id;
};

#define ENTRIES 64

extern unsigned element_size;

int main(void)
{
  struct recordt *records = malloc(ENTRIES * sizeof(struct recordt));
  __CPROVER_assume(records != NULL);
  __CPROVER_assume(element_size == sizeof(struct recordt));

  for(unsigned i = 0; i < 4; ++i)
  {
    struct recordt *r = (struct recordt *)((char *)records + i * element_size);
    r->status = 1;
    r->length = 64;
    r->id = (uint16_t)i;
  }

  struct recordt *third =
    (struct recordt *)((char *)records + 2 * element_size);
  assert(third->id == 2);
  assert(third->id == 3);

  return 0;
}
