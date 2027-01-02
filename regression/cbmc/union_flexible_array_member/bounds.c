#include <stdint.h>
#include <stdlib.h>

// Accesses to flexible array members of unions (a GCC and Clang extension)
// are checked like those to flexible array members of structs: they must be
// within the object being accessed.

struct EntryArrayObject
{
  uint64_t next_entry_array_offset;
  union
  {
    uint64_t regular[];
    uint32_t compact[];
  } items;
};

union Inline
{
  uint64_t n;
  uint8_t s[];
};

struct Flexible
{
  uint64_t n;
  uint8_t s[];
};

int main(void)
{
  struct EntryArrayObject *o = malloc(sizeof(*o) + 2 * sizeof(uint64_t));
  __CPROVER_assume(o);
  struct EntryArrayObject e;
  union Inline l;
  union Inline arr[2];
  struct Flexible f;

  int choice;
  switch(choice)
  {
  case 0:
    o->items.regular[1] = 1;
    break;
  case 1:
    o->items.regular[2] = 1; // out of bounds
    break;
  case 2:
    o->items.compact[3] = 1;
    break;
  case 3:
    o->items.compact[4] = 1; // out of bounds
    break;
  case 4:
    e.items.regular[0] = 1; // out of bounds
    break;
  case 5:
    l.s[7] = 1;
    break;
  case 6:
    l.s[8] = 1; // out of bounds
    break;
  case 7:
    arr[0].s[15] = 1;
    break;
  case 8:
    arr[0].s[16] = 1; // out of bounds
    break;
  case 9:
    f.s[0] = 1; // out of bounds, as with a flexible array member of a struct
    break;
  }

  return 0;
}
