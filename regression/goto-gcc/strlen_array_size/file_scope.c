#include <string.h>

// GCC evaluates strlen of a string literal at compile time, but the result is
// not an integer constant expression: this is a variable-length array, which
// GCC rejects at file scope ("variably modified 'a' at file scope").
char a[strlen("abc")];

int main(void)
{
  return 0;
}
