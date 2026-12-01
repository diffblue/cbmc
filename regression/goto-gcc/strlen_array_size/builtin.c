#include <string.h>

// __builtin_strlen of a string literal is an integer constant expression in
// GCC, unlike strlen, and strlen remains a constant in other contexts
char a[__builtin_strlen("abc")];
_Static_assert(sizeof(a) == 3, "file scope");
_Static_assert(strlen("abc") == 3, "static assertion");

enum
{
  N = strlen("abcd")
};

int main(int argc, char *argv[])
{
  (void)argv;
  char b[__builtin_strlen("abcd")];
  _Static_assert(sizeof(b) == 4, "block scope");
  // a variable-length array of size 2
  char c[strlen("ab")];
  switch(argc)
  {
  case strlen("a"):
    return sizeof(c) == 2 && N == 4 ? 0 : 1;
  default:
    return 1;
  }
}
