#include <string.h>

int main(void)
{
  // a variable-length array, as in GCC, so that its size is not a constant
  // ("expression in static assertion is not constant")
  char a[strlen("abc")];
  _Static_assert(sizeof(a) == 3, "not a constant in GCC");
  return 0;
}
