#include <stdlib.h>

size_t __VERIFIER_nondet_size_t(void);

int main()
{
  size_t s = __VERIFIER_nondet_size_t();
  char *p = malloc(s);
  // at __CPROVER_max_malloc_size p + s would overflow; all larger values of s
  // make malloc return NULL when using --malloc-fail-null
  if(p != NULL && s != __CPROVER_max_malloc_size)
  {
    char *q = p + s;
    __CPROVER_assert(__CPROVER_r_ok(q, 0), "should be valid");
    __CPROVER_assert(!__CPROVER_r_ok(q + 1, 0), "should fail");
  }
}
