#include <stdlib.h>

void h(char *p, char *q, char *r)
  // clang-format off
  __CPROVER_requires(
    __CPROVER_is_freeable(p) && __CPROVER_is_freeable(q) &&
    __CPROVER_is_freeable(r))
  __CPROVER_frees(p, q, r)
// clang-format on
{
  free(p);
  free(q);
  free(r);
}

void foo(char *p, char *q, char *r)
  // clang-format off
  __CPROVER_requires(
    __CPROVER_is_freeable(p) && __CPROVER_is_freeable(q) &&
    __CPROVER_is_freeable(r))
  __CPROVER_frees(p, q, r)
// clang-format on
{
  h(p, q, r);
}

int main()
{
  char *p = malloc(1);
  char *q = malloc(1);
  char *r = malloc(1);
  foo(p, q, r);
  return 0;
}
