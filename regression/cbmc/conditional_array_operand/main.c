#include <assert.h>

char tab[4];
const char ctab[2] = "a";

int main(int argc, char *argv[])
{
  (void)argv;
  int c = argc > 5;

  char *p = c ? 0 : tab;
  assert(c ? p == 0 : p == &tab[0]);

  const char *q = c ? ctab : (void *)0;
  assert(c ? *q == 'a' : q == 0);

  assert((c ? tab : 0) == (c ? &tab[0] : 0));
  return 0;
}
