#include <stdint.h>

int main()
{
  int16_t a[16][16];
  // clang-format off
  __CPROVER_assume(__CPROVER_forall {
    uint32_t i;
    i < 16 ==> __CPROVER_forall { uint8_t j; j < 16 ==> a[i][j] >= 0 }
  });
  __CPROVER_assert(
    !__CPROVER_exists {
      uint32_t k;
      k < 16 && __CPROVER_exists { uint8_t l; l < 16 && a[k][l] < 0 }
    },
    "non-negative");
  // clang-format on
  return 0;
}
