#include <assert.h>
#include <stddef.h>
#include <stdint.h>

int main()
{
  // 1. Constant-after-flattening index via __CPROVER_POINTER_OBJECT
  int local_a = 1;
  int local_b = 2;
  void *tbl[4096] = {0};
  size_t id_a = __CPROVER_POINTER_OBJECT(&local_a);
  size_t id_b = __CPROVER_POINTER_OBJECT(&local_b);
  assert(id_a < 4096 && id_b < 4096 && id_a != id_b);
  tbl[id_a] = &local_a;
  tbl[id_b] = &local_b;
  assert(tbl[id_a] == &local_a);
  assert(tbl[id_b] == &local_b);

  // 2. Partially constant symbolic index (only bits 0..1 free, bit 4 locked to 1)
  uint32_t arr[64] = {0};
  arr[0] = 10u;
  arr[15] = 15u;
  arr[20] = 20u;

  unsigned raw;
  unsigned idx = (raw & 3u) | 16u; // matches only {16, 17, 18, 19}
  arr[idx] = 999u;
  assert(arr[idx] == 999u);
  assert(arr[0] == 10u);
  assert(arr[15] == 15u);
  assert(arr[20] == 20u);

  // 3. Symbolic pointer object id (two possible constant object IDs)
  int cond;
  int *p = cond ? &local_a : &local_b;
  size_t id_p = __CPROVER_POINTER_OBJECT(p);
  assert(tbl[id_p] == p);

  // 4. Signed index with constant upper bits
  int sraw;
  int sidx = (sraw & 3) | 4; // matches only {4, 5, 6, 7}
  arr[3] = 3u;
  arr[8] = 8u;
  arr[sidx] = 777u;
  assert(arr[sidx] == 777u);
  assert(arr[3] == 3u);
  assert(arr[8] == 8u);

  return 0;
}
