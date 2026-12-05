#include "list.h"

#include <assert.h>

// This file holds the external definitions of the inline functions
// (C11 6.7.4p7) and an array-based implementation.
extern inline int list_size(list_t l);
extern inline iterator_t list_iterator(list_t l);

struct impl
{
  struct impl_base base;
  int count;
  int elements[3];
};

static int array_size(list_t l)
{
  return l->count;
}

static const struct vtable array_vtable = {array_size};

int main(void)
{
  struct impl array = {{&array_vtable}, 3, {1, 2, 3}};
  assert(list_size(&array) == 3);
  assert(list_iterator(&array).list == &array);

  list_t linked = linked_list_create();
  assert(list_size(linked) == 2);
  assert(linked_list_size(linked) == 2);
  assert(linked_list_size(&array) == 3);
  assert(list_size(linked) == 1); // fails
  return 0;
}
