#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

// systemd's struct EntryArrayObject (sd-journal/journal-def.h), where
// DECLARE_FLEX_ARRAY(type, name) is `type name[]` with GCC 15 or later and
// Clang 19 or later
struct EntryArrayObject
{
  uint64_t next_entry_array_offset;
  union
  {
    uint64_t regular[];
    uint32_t compact[];
  } items;
};

// an anonymous union, as in systemd's DnsSvcParam (shared/dns-rr.h)
struct Param
{
  uint32_t length;
  union
  {
    uint32_t value32[];
    uint8_t value[];
  };
};

union Inline
{
  uint64_t n;
  uint8_t s[];
};

int main(void)
{
  assert(sizeof(struct EntryArrayObject) == 8);
  assert(offsetof(struct EntryArrayObject, items) == 8);
  assert(sizeof(struct Param) == 4);
  assert(offsetof(struct Param, value) == 4);
  assert(sizeof(union Inline) == 8);

  // members of a dynamically allocated object
  struct EntryArrayObject *o = malloc(sizeof(*o) + 2 * sizeof(uint64_t));
  __CPROVER_assume(o);
  o->items.regular[1] = 0x0000000200000001u;
  assert(o->items.compact[2] == 1 && o->items.compact[3] == 2);
  unsigned i;
  __CPROVER_assume(i < 4);
  o->items.compact[i] = i;
  assert(o->items.compact[i] == i);
  free(o);

  // a type-punned constant buffer
  uint32_t buffer[3] = {2, 0x04030201u, 7};
  struct Param *p = (struct Param *)buffer;
  assert(p->value32[1] == 7);
  assert(p->value[1] == 2);
  uint32_t *v = p->value32;
  assert(v[0] == 0x04030201u);
  p->value[4] = 9;
  assert(buffer[2] == 9);

  // a flexible array member within the union's size, and in an array
  union Inline l;
  l.n = 0x0807060504030201u;
  assert(l.s[0] == 1 && l.s[7] == 8);
  union Inline arr[2];
  arr[1].n = 0x1817161514131211u;
  assert(arr[0].s[8] == 0x11 && arr[0].s[15] == 0x18);

  return 0;
}
