#include <stdlib.h>

int a, b, c;

void h(char *p)
  // clang-format off
  __CPROVER_requires(__CPROVER_is_freeable(p))
  __CPROVER_assigns(a, b, c)
  __CPROVER_frees(p)
// clang-format on
{
  a = 1;
  b = 1;
  c = 1;
  free(p);
}

void foo(char *p)
  // clang-format off
  __CPROVER_requires(__CPROVER_is_freeable(p))
  __CPROVER_assigns(a, b, c)
  __CPROVER_frees(p)
// clang-format on
{
  h(p);
}

int main()
{
  char *p = malloc(1);
  foo(p);
  return 0;
}
