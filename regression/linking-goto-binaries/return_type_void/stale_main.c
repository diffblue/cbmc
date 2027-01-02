#include <assert.h>

// defined with return type int in stale_def.c
int f(void);
void first(void);

int main(void)
{
  first();
  int r = f();
  assert(r == 42);
  return 0;
}
