#include <assert.h>
#include <string.h>

int main()
{
  char A[16] = "abcdef";
  __builtin___strncat_chk(A, "123", 2, sizeof(A));
  assert(strlen(A) == 8);

  // 9 bytes are required
  char B[8] = "abcdef";
  __builtin___strncat_chk(B, "123", 2, sizeof(B)); // expected to fail

  return 0;
}
