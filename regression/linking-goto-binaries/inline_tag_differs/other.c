#include "list.h"

// A linked implementation: struct impl is defined differently from main.c.
struct impl
{
  struct impl_base base;
  struct impl *next;
};

static int linked_size(list_t l)
{
  int n = 0;
  for(; l; l = l->next)
    ++n;
  return n;
}

static const struct vtable linked_vtable = {linked_size};

static struct impl second = {{&linked_vtable}, 0};
static struct impl first = {{&linked_vtable}, &second};

list_t linked_list_create(void)
{
  return &first;
}

int linked_list_size(list_t l)
{
  iterator_t it = list_iterator(l);
  return list_size(it.list) + it.position;
}
