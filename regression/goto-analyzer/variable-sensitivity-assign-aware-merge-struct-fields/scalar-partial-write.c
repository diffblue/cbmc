#include <assert.h>

int x;

void f(int c)
{
  if(c)
    x = 0;
}

int main(void)
{
  x = 1;
  f(1);
  f(0);
  x = 5;
  f(1); // sets x to 0
  assert(x == 5);
  return 0;
}
