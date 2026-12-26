#include <stddef.h>

struct s
{
  char c;
  int i;
  char a[10];
};

// ghostscript's offset_of (base/stdpre.h)
#define offset_of(type, memb)                                                  \
  ((int)((char *)&((type *)0)->memb - (char *)((type *)0)))

// GCC and Clang fold differences of integers converted to pointers, null
// pointers included, also where an integer constant expression is required
enum
{
  OFFSET_I = offset_of(struct s, i),
  ADDRESS = (char *)72 - (char *)0
};

_Static_assert(OFFSET_I == offsetof(struct s, i), "enumerator");
_Static_assert(ADDRESS == 72, "integer address");
_Static_assert(
  offset_of(struct s, a[3]) == offsetof(struct s, a) + 3,
  "array element");
_Static_assert((char *)0 - (char *)0 == 0, "null pointers");
_Static_assert((char *)0 - (char *)72 == -72, "negative difference");
_Static_assert((char *)80 - (char *)8 == 72, "two integer addresses");
_Static_assert(
  (int *)(3 * sizeof(int)) - (int *)0 == 3,
  "difference in elements");
_Static_assert(
  sizeof((char *)72 - (char *)0) == sizeof(ptrdiff_t),
  "type ptrdiff_t");

struct bit_field
{
  unsigned x : offset_of(struct s, i);
};

static char array[offset_of(struct s, a)];
_Static_assert(sizeof(array) == offsetof(struct s, a), "array size");

static int designated[] = {[offset_of(struct s, i)] = 1};
_Static_assert(
  sizeof(designated) == (offsetof(struct s, i) + 1) * sizeof(int),
  "array designator");

int main(int argc, char *argv[])
{
  (void)argv;
  // the initializer of an object with static storage duration (ghostscript's
  // psi/zdevcal.c and others)
  static const struct
  {
    const char *key;
    short offset;
  } items[] = {
    {"c", offset_of(struct s, c)},
    {"i", offset_of(struct s, i)},
    {"a", offset_of(struct s, a)}};
  static const ptrdiff_t address = (char *)72 - (char *)0;

  switch(argc)
  {
  case offset_of(struct s, i):
    return items[1].offset + (int)address;
  }

  return 0;
}
