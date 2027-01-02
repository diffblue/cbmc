// __builtin_counted_by_ref (GCC 15, Clang 19) and the counted_by attribute,
// as the Linux kernel uses them in kmalloc_flex (__set_flex_counter) and
// typeof_flex_counter.
#include <assert.h>
#include <stddef.h>
#include <stdlib.h>

struct a
{
  int n;
  short arr[] __attribute__((counted_by(n)));
};
struct b
{
  struct
  {
    unsigned char len;
  };
  long pad;
  char arr[] __attribute__((__counted_by__(len)));
};
struct c
{
  int other;
  char arr[];
};

// the Linux kernel's typeof_flex_counter and __set_flex_counter
#define typeof_flex_counter(FAM)                                               \
  typeof(_Generic(                                                             \
    __builtin_counted_by_ref(FAM),                                             \
    void *: (size_t)0,                                                         \
    default: *__builtin_counted_by_ref(FAM)))
#define set_flex_counter(FAM, COUNT)                                           \
  (*_Generic(                                                                  \
     __builtin_counted_by_ref(FAM),                                            \
     void *: &(size_t){0},                                                     \
     default: __builtin_counted_by_ref(FAM)) = (COUNT))

_Static_assert(
  __builtin_types_compatible_p(typeof_flex_counter(((struct a *)0)->arr), int),
  "counter type");
_Static_assert(
  __builtin_types_compatible_p(
    typeof_flex_counter(((struct b *)0)->arr),
    unsigned char),
  "counter in an anonymous member");
_Static_assert(
  __builtin_types_compatible_p(
    typeof_flex_counter(((struct c *)0)->arr),
    size_t),
  "no counter");

int main(void)
{
  struct a *p = malloc(sizeof(struct a) + 4 * sizeof(short));
  struct b *q = malloc(sizeof(struct b) + 4);
  struct c *r = malloc(sizeof(struct c) + 4);
  if(!p || !q || !r)
    return 0;
  set_flex_counter(p->arr, 4);
  set_flex_counter(q->arr, 3);
  set_flex_counter(r->arr, 2);
  assert(p->n == 4);
  assert(q->len == 3);
  assert(__builtin_counted_by_ref(p->arr) == &p->n);
  assert(__builtin_counted_by_ref(r->arr) == 0);
  return 0;
}
