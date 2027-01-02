#include "other.h"

#include <assert.h>

int main()
{
  p.x = 123;

  assert(p.x == 123);

  int i = get();

  // get() reads p from other.c, where its definition has a section attribute
  assert(i == 123);

  return 0;
}
