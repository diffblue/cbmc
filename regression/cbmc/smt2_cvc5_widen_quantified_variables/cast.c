#include <stddef.h>
#include <stdint.h>

int main()
{
  int16_t a[256], b[256], c[256];
  // clang-format off
  // The front end casts each index to signed long, so these indices have two
  // casts: (signed long)(uint64_t)i, (signed long)(uint32_t)j and
  // (signed long)(size_t)k.
  __CPROVER_assume(__CPROVER_forall {
    uint32_t i;
    (i < 256) ==> a[(uint64_t)i] >= 0
  });
  __CPROVER_assume(__CPROVER_forall {
    uint16_t j;
    (j < 256) ==> b[(uint32_t)j] >= 0
  });
  __CPROVER_assume(__CPROVER_forall {
    int32_t k;
    (0 <= k && k < 256) ==> c[(size_t)k] >= 0
  });
  __CPROVER_assert(
    __CPROVER_forall {
      uint32_t l;
      (l < 256) ==> a[l] > -1 && b[l] > -1 && c[l] > -1
    },
    "non-negative");
  // clang-format on
  return 0;
}
