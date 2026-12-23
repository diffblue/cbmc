#include <stdlib.h>
int x;
int main(void)
{
  // rand constrains its nondeterministic result with an assumption, which
  // does not hide the read of x
  int r = rand() + x;
  return r;
}
