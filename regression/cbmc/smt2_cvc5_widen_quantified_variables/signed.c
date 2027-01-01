#include <stdint.h>

int main()
{
  int16_t a[256];
  // clang-format off
  __CPROVER_assume(__CPROVER_forall {
    int32_t j;
    (0 <= j && j < 256) ==> a[j] >= 0
  });
  __CPROVER_assert(
    __CPROVER_forall {
      int32_t k;
      (0 <= k && k < 256) ==> a[k] > -1
    },
    "non-negative");
  // clang-format on
  return 0;
}
