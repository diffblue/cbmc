#include <stddef.h>
#include <stdlib.h>

// A comparison loop whose invariant states that the bytes compared so far
// are equal, over buffers of any size: the quantifier's upper bound is the
// loop counter, and nothing bounds it by a constant.
void main()
{
  size_t n;
  unsigned char *p = malloc(n), *q = malloc(n);
  __CPROVER_assume(p && q);
  size_t i = 0;
  while(i < n && p[i] == q[i])
    // clang-format off
    __CPROVER_assigns(i)
    __CPROVER_loop_invariant(
      i <= n &&
      __CPROVER_forall { size_t j; j < i ==> p[j] == q[j] }
    )
    // clang-format on
    {
      i++;
    }
  size_t k;
  __CPROVER_assume(k < i);
  __CPROVER_assert(p[k] == q[k], "the bytes before i are equal");
}
