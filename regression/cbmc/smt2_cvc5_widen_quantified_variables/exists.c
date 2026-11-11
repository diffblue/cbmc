#include <stdint.h>

int main()
{
  int16_t a[256];
  __CPROVER_assume(a[17] == 5);
  // clang-format off
  __CPROVER_assert(
    __CPROVER_exists { uint32_t k; k < 256 && a[k] == 5 }, "found");
  // clang-format on
  return 0;
}
