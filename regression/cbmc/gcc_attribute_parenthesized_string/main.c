#include <assert.h>

#ifdef __GNUC__
int f(void)
{
  return 1;
}

__attribute__((section((".text.init")))) int a1(void)
{
  return 2;
}

int g(void) __attribute__((alias(("f"))));
#endif

int main()
{
#ifdef __GNUC__
  assert(a1() == 2);
  assert(g() == 1);
#endif
  return 0;
}
