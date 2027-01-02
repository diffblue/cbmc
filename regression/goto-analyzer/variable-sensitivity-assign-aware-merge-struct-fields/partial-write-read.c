#include <assert.h>

struct s
{
  int x;
  int y;
} g;

int n;

void f(int c)
{
  if(c)
    g.x = 0;
  g.y = n;
}

int main(void)
{
  n = 1;
  f(1);
  n = 2;
  f(0);
  g.x = 5;
  n = 3;
  f(1); // sets g.x to 0
  assert(g.x == 5);
  assert(g.y == 3);
  return 0;
}
