#include <assert.h>

int g;

int f(int x)
{
  int y = 1;
  assert(y == 1);
  assert(x == 2);
  return x;
}

void set_g(void)
{
  g = 1;
}

int not_called(int z)
{
  int w = 3;
  assert(w == 3);
  return z;
}

int main(void)
{
  g = 0;
  int r = f(2);
  assert(r == 2);
  set_g();
  assert(g == 0);
  return 0;
}
