#include <assert.h>
#include <string.h>

int main()
{
  char A[16] = "abcdef";
  strncat(A, "123", 2);
  assert(strlen(A) == 8);

  // the source is shorter than the bound
  strncat(A, "123", 5);
  assert(strlen(A) == 11);

  // 9 bytes are required
  char B[8] = "abcdef";
  strncat(B, "123", 2); // expected to fail

  return 0;
}
