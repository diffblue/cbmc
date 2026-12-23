#include <assert.h>

int outer(int n, void (*parent)(void))
{
  int x = n;

  void bump(void)
  {
    x++;
  }

  if(n == 0)
  {
    // with GCC, this increments x of the activation that created `parent`
    parent();
    return x;
  }

  int r = outer(n - 1, bump);
  assert(r == 1); // fails with GCC: r == 0
  assert(x == 1); // fails with GCC: x == 2
  return x;
}

void nop(void)
{
}

int main(void)
{
  outer(1, nop);
  return 0;
}
