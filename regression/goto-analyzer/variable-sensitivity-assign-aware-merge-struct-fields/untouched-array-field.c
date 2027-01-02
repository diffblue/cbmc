#include <assert.h>

struct s
{
  int x;
  int arr[2];
};

struct s g;

void f(void)
{
  g.x = 0;
}

int main(void)
{
  g.x = 1;
  g.arr[1] = 1;
  f();
  g.x = 2;
  g.arr[1] = 2;
  f();
  assert(g.x == 0);
  assert(g.arr[1] == 2);
  return 0;
}
