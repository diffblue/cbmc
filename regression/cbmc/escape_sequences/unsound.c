#include <assert.h>

int main(void)
{
  // gcc and clang: "\0123" is "\012" "3", and "\8" is "8"
  assert(sizeof("\0123") == 2);
  assert("\8"[0] == 8);
  return 0;
}
