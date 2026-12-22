#include <assert.h>

struct s
{
  int x;
  int y;
} global;

int g, h;

// Called with pointers to different objects, so that p is top in the callee
// and the write through it may change any object.
void set(int *p)
{
  *p = 7;
}

// Called twice with the same pointer, but the merged state at the start of
// the callee has two values of global.x, and global as a whole is top.
void via_ptr(struct s *p)
{
  p->y = 7;
}

int main(void)
{
  g = 1;
  h = 1;
  set(&g);
  assert(g == 7);
  set(&h);
  assert(h == 7);

  global.x = 1;
  via_ptr(&global);
  assert(global.y == 7);
  global.x = 2;
  via_ptr(&global);
  assert(global.y == 7);
}
