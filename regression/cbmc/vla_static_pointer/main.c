#include <assert.h>

int B[4][4];

int *f(int m)
{
  // A block-scope pointer to a variable length array may have static storage
  // duration (C11 6.7.6.2p10, example 4). The array size is evaluated each
  // time the declaration is reached (C11 6.8p3), while q keeps its value.
  static int(*q)[m] = &B[0];
  assert(sizeof(*q) == m * sizeof(int));
  int *old = *q;
  ++q;
  assert(*q == old + m);
  return *q;
}

int *g(int m, int depth)
{
  static int(*r)[m] = (int(*)[m])B;
  if(depth > 0)
    g(m / 2, depth - 1);
  // the size from this call's declaration is still in effect
  int *old = *r;
  ++r;
  assert(*r == old + m);
  return *r;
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

  // g(2, 0) advances r by 2 elements, then g(4, 1) by 4 more
  p = g(4, 1);
  assert(p == &B[1][2]);
  return 0;
}
