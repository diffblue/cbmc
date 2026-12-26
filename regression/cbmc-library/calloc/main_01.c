#include <assert.h>
#include <stdlib.h>

int main()
{
  int *x = calloc(sizeof(int), 2);
  assert(*x == 0);
  // a write to the second element, whose step shows the type of the object
  x[1] = 42;
  return 0;
}
