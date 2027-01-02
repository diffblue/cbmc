#include <assert.h>

extern int called;
// defined with return type struct large in def_large.c
void make_large(int);

int main(void)
{
  make_large(7);
  assert(called == 7);
  return 0;
}
