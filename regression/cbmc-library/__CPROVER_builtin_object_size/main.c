#include <stdlib.h>

// __builtin_object_size of a pointer variable: compilers answer "don't know"
// without optimisation and the remaining bytes with optimisation.  The
// model __CPROVER_builtin_object_size permits any answer within the bounds
// that all measured compilers respect.
int main(void)
{
  char buf[10];
  char *p = buf + 2;
  size_t s0 = __builtin_object_size(p, 0);
  size_t s1 = __builtin_object_size(p, 1);
  size_t s2 = __builtin_object_size(p, 2);
  size_t s3 = __builtin_object_size(p, 3);
  __CPROVER_assert(s0 == (size_t)-1 || s0 >= 8, "type 0: an upper bound");
  __CPROVER_assert(s2 <= 8, "type 2: a lower bound");
  __CPROVER_assert(s3 <= 8, "type 3: a lower bound");

  char *m = malloc(17);
  if(m)
  {
    size_t d = __builtin_dynamic_object_size(m, 0);
    __CPROVER_assert(d == (size_t)-1 || d >= 17, "malloc: an upper bound");
    free(m);
  }

#ifdef __CPROVER__
  // both answers that compilers give are possible
  __CPROVER_assert(s0 != (size_t)-1, "type 0 may be don't know");
  __CPROVER_assert(s0 != 8, "type 0 may be exact");
  __CPROVER_assert(s2 != 0, "type 2 may be don't know");
  __CPROVER_assert(s2 != 8, "type 2 may be exact");
  // the subobject of p is not known: type 1 is not constrained
  __CPROVER_assert(s1 == (size_t)-1 || s1 >= 8, "type 1 may be anything");
#endif

  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
