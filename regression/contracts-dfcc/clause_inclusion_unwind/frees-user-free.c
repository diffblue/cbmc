#include <stdlib.h>

int log_buf[8];

// A free with a loop, which write_set_deallocate_freeable inlines.
void free(void *p)
{
  for(int i = 0; i < 8; i++)
    log_buf[i] = 0;
  __CPROVER_deallocate(p);
}

void h(char *p, char *q, char *r)
  // clang-format off
  __CPROVER_requires(
    __CPROVER_is_freeable(p) && __CPROVER_is_freeable(q) &&
    __CPROVER_is_freeable(r))
  __CPROVER_assigns(__CPROVER_object_whole(log_buf))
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
  __CPROVER_assigns(__CPROVER_object_whole(log_buf))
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
