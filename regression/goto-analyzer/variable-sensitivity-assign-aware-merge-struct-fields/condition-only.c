#include <assert.h>

struct s
{
  int x;
  int y;
} g;

int n;

void f(void)
{
  if(g.x == 1)
    n = 1;
}

int main(void)
{
  g.x = 1;
  g.y = 1;
  f();
  assert(g.y == 1);
  g.x = 2;
  g.y = 2;
  f();
  assert(g.x == 2);
  assert(g.y == 2);
  return 0;
}
