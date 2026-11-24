#include <assert.h>

extern int destroyed;
// defined with return type int in void_other.c
void destroy(void);

int main(void)
{
  destroy();
  assert(destroyed == 1);
  return 0;
}
