#include "list.h"

#include <assert.h>

// struct impl is incomplete in this file, which holds the external
// definitions of the inline functions (C11 6.7.4p7).
extern inline int list_size(list_t l);
extern inline iterator_t list_iterator(list_t l);

int main(void)
{
  list_t array = array_list_create();
  list_t linked = linked_list_create();

  assert(list_size(array) == 3);
  assert(list_size(linked) == 2);
  assert(list_iterator(linked).list == linked);
  assert(array_list_size(array) == 3);
  assert(array_list_size(linked) == 2);
  assert(linked_list_size(array) == 3);
  assert(linked_list_size(linked) == 2);
  assert(linked_list_size(linked) == 1); // fails
  return 0;
}
