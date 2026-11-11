#include <stdint.h>

int main()
{
  int16_t a[256];
  __CPROVER_assume(a[0x100000000ll] == 5);
  // clang-format off
  __CPROVER_assert(
    __CPROVER_exists {
      uint32_t k;
      a[k] == 5 && (uint64_t)k == 0x100000000ull
    },
    "no uint32_t equals 2^32");
  // clang-format on
  return 0;
}
