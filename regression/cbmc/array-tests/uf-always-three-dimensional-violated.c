#include <assert.h>

int main(void)
{
  int a[70][70][70];
  unsigned i, j, k;
  __CPROVER_assume(i < 70 && j < 70 && k < 70);
  a[i][j][k] = 5;
  a[1][2][3] = 7;
  assert(a[i][j][k] == 5);
  return 0;
}
