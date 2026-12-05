// A third implementation of struct impl, in a file without the inline
// functions of list.h.
#define LIST_TYPES_ONLY
#include "list.h"

#include <assert.h>

struct impl
{
  struct impl_base base;
  long count;
};

static int counted_size(list_t l)
{
  return (int)l->count;
}

static const struct vtable counted_vtable = {counted_size};

int main(void)
{
  struct impl counted = {{&counted_vtable}, 4};
  list_t array = array_list_create();
  list_t linked = linked_list_create();

  assert(array_list_size(array) == 3);
  assert(array_list_size(&counted) == 4);
  assert(linked_list_size(linked) == 2);
  assert(linked_list_size(&counted) == 4);
  assert(linked_list_size(linked) == 1); // fails
  return 0;
}
