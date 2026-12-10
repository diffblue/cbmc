#include <assert.h>

int main(void)
{
  int a[70][70][70];
  unsigned i, j, k, x, y, z;
  __CPROVER_assume(i < 70 && j < 70 && k < 70);
  __CPROVER_assume(x == i && y == j && z == k);
  a[i][j][k] = 5;
  assert(a[x][y][z] == 5);
  return 0;
}
