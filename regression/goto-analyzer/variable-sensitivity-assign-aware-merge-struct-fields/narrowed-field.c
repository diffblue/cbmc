#include <assert.h>

struct s
{
  int x;
  int y;
};

struct s g1, g2;

void narrow(void)
{
  __CPROVER_assume(g1.x == 1);
}

void narrow_and_write(void)
{
  g2.y = 3;
  __CPROVER_assume(g2.x == 1);
}

int main(int argc, char **argv)
{
  g1.x = argc;
  g1.y = 2;
  narrow();
  assert(g1.x == 1);
  assert(g1.y == 2);

  g2.x = argc;
  g2.y = 1;
  narrow_and_write();
  assert(g2.x == 1);
  assert(g2.y == 3);
  return 0;
}
