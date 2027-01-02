#include <assert.h>

// C11 5.1.2.2.1 permits main to be defined "in some other implementation-defined
// manner". GCC and Clang accept a single parameter, which receives the argument
// count (binutils/testsuite/binutils-all/aarch64/objdumpM1.c).
int main(int arg)
{
  assert(arg >= 0);
  assert(arg != 2);
  return 0;
}
