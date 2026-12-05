#include <assert.h>

// a weak definition, which the strong definition in supp.c, linked after
// this file, replaces
__attribute__((weak)) int value(void)
{
  return 1;
}

int main()
{
  assert(value() == 2);
  return 0;
}
