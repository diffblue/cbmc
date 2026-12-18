#include <assert.h>

int main(void)
{
#ifdef __GNUC__
  unsigned x;
  __CPROVER_assume(x > 1);

  // systemd's ASSERT_EQ(expr1, expr2) declares typeof(expr1) _expr1 = (expr1)
  typeof(x > 0) e = (x > 0);
  e += 2;
  assert(e == 3);

  typeof(!x) n = -1;
  assert(n < 0);

  __auto_type a = x == 1;
  a -= 1;
  assert(a == -1);
#endif
  return 0;
}
