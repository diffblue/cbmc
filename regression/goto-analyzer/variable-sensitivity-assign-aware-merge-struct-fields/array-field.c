#include <assert.h>

struct s
{
  int x;
  int arr[3];
};

struct s g;

void f(void)
{
  g.arr[1] = 4;
}

int main(void)
{
  g.x = 1;
  g.arr[1] = 1;
  f();
  assert(g.arr[1] == 4);
  assert(g.x == 1);
  g.x = 2;
  g.arr[1] = 2;
  f();
  assert(g.x == 2);
  return 0;
}
