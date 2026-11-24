#include "list.h"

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

static struct impl array = {{&array_vtable}, 3, {1, 2, 3}};

list_t array_list_create(void)
{
  return &array;
}

int array_list_size(list_t l)
{
  return list_size(l);
}
