#include <assert.h>

int B[4][4];

int *f(int m)
{
  typedef int row[m];
  // q has static storage duration and a variably modified type: the size of
  // row is evaluated each time the typedef is reached (C11 6.8p3), while q
  // keeps its value.
  static row *q = &B[0];
  assert(sizeof(*q) == m * sizeof(int));
  int *old = *q;
  ++q;
  assert(*q == old + m);
  return *q;
}

int main(void)
{
  int *p = f(4);
  assert(p == &B[1][0]);
  p = f(2);
  assert(p == &B[1][2]);
  p = f(1);
  assert(p == &B[1][3]);
  // fails: q was advanced by 4, 2, and 1 elements, not by 4 each time
  assert(p == &B[3][0]);
  return 0;
}
