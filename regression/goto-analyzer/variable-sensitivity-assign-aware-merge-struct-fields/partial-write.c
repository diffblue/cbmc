#include <assert.h>

struct s
{
  int x;
  int y;
} g;

void f(int c)
{
  if(c)
    g.x = 0;
  else
    g.y = 3;
}

int main(void)
{
  g.x = 1;
  g.y = 1;
  f(1);
  f(0);
  g.x = 5;
  g.y = 5;
  f(1); // sets g.x to 0
  assert(g.x == 5);
  assert(g.y == 5);
  return 0;
}
