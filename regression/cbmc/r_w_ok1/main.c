#include <assert.h>
#include <stdlib.h>

size_t __VERIFIER_nondet_size_t(void);

int main()
{
  int *p = NULL;

  assert(!__CPROVER_r_ok(p, sizeof(int)));
  assert(!__CPROVER_w_ok(p, sizeof(int)));

  p = malloc(sizeof(int));

  assert(__CPROVER_r_ok(p, 1));
  assert(__CPROVER_w_ok(p, 1));
  assert(__CPROVER_r_ok(p, sizeof(int)));
  assert(__CPROVER_w_ok(p, sizeof(int)));

  size_t n = __VERIFIER_nondet_size_t();
  char *arbitrary_size = malloc(n);

  assert(__CPROVER_r_ok(arbitrary_size, n));
  assert(__CPROVER_w_ok(arbitrary_size, n));

  assert(__CPROVER_r_ok(arbitrary_size, n + 1));
  assert(__CPROVER_w_ok(arbitrary_size, n + 1));
}
