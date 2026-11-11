#include <stdint.h>

int main()
{
  int16_t a[256];
  __CPROVER_assume(a[-2147483649ll] == 5);
  // clang-format off
  __CPROVER_assert(
    __CPROVER_exists {
      int32_t k;
      a[k] == 5 && (int64_t)k == -2147483649ll
    },
    "no int32_t equals -2^31-1");
  // clang-format on
  return 0;
}
