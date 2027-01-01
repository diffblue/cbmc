#include <string.h>

// The trace shows the values of variable-length arrays that memset and
// memcpy write.
int main(void)
{
  unsigned n;
  __CPROVER_assume(n >= 2 && n <= 4);
  int src[n];
  int dst[n];
  memset(src, 0, n * sizeof(int));
  src[1] = 5;
  memcpy(dst, src, n * sizeof(int));
  int y = dst[1];
  __CPROVER_assert(n != 3, "expected to fail");
  return 0;
}
