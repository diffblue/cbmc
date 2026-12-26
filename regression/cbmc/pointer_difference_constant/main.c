#include <assert.h>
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

int main(void)
{
  // the initializer of an object with static storage duration must be
  // constant (ghostscript's psi/zdevcal.c and others)
  static const struct
  {
    const char *key;
    short offset;
  } items[] = {
    {"c", offset_of(struct s, c)},
    {"i", offset_of(struct s, i)},
    {"a3", offset_of(struct s, a[3])}};
  static const ptrdiff_t differences[] = {
    (char *)72 - (char *)0,
    (char *)0 - (char *)72,
    (char *)0 - (char *)0,
    (int *)(3 * sizeof(int)) - (int *)0};

  assert(items[0].offset == offsetof(struct s, c));
  assert(items[1].offset == offsetof(struct s, i));
  assert(items[2].offset == offsetof(struct s, a) + 3);
  assert(differences[0] == 72);
  assert(differences[1] == -72);
  assert(differences[2] == 0);
  assert(differences[3] == 3);

  return 0;
}
