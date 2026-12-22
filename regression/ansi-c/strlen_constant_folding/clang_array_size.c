#include <string.h>

// Clang folds strlen of a string literal to a constant array size ("variable
// length array folded to constant array as an extension"), unlike GCC
char a[strlen("abc")];
_Static_assert(sizeof(a) == 3, "file scope");

int main(void)
{
  char b[strlen("abcd")];
  _Static_assert(sizeof(b) == 4, "block scope");
  return 0;
}
