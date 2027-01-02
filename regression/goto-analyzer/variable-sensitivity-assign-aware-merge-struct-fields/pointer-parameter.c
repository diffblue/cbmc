#include <assert.h>

struct s
{
  int x;
  int y;
} global;

void via_ptr(struct s *p)
{
  p->y = 7;
}

int main(void)
{
  global.x = 1;
  via_ptr(&global);
  assert(global.y == 7);
  global.x = 2;
  via_ptr(&global);
  assert(global.y == 7);
  return 0;
}
