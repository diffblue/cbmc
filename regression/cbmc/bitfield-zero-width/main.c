#include <assert.h>

struct s
{
  int a : 4;
  int : 0;
  int b : 4;
  unsigned c : 3;
  unsigned : 0;
  char d;
};

struct s global;

int main(void)
{
  struct s local = {1, 2, 3, 4};
  struct s copy = local;
  global = copy;
  assert(global.a == 1 && global.b == 2 && global.c == 3 && global.d == 4);
  assert(global.a == 2);
  return 0;
}
