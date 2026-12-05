#include <assert.h>
#include <stdint.h>

int main(void)
{
  int a[4];

  // glib's g_atomic_pointer_add: the operand is not scaled by the size of the
  // type pointed to
  void *p = &a[0];
  void *old = __atomic_fetch_add(&p, 2 * sizeof(int), __ATOMIC_SEQ_CST);
  assert(old == &a[0]);
  assert(p == &a[2]);

  int *q = &a[3];
  assert(__atomic_sub_fetch(&q, sizeof(int), __ATOMIC_SEQ_CST) == &a[2]);
  *q = 42;
  assert(a[2] == 42);

  assert(__sync_fetch_and_add(&q, sizeof(int)) == &a[2]);
  assert(__sync_sub_and_fetch(&q, 3 * sizeof(int)) == &a[0]);
  assert(__atomic_add_fetch(&q, 1, __ATOMIC_SEQ_CST) == (int *)((char *)a + 1));

  // the bit-wise operations combine the addresses as integers
  uintptr_t mask = 3;
  int *r = &a[1];
  __atomic_fetch_or(&r, mask, __ATOMIC_SEQ_CST);
  assert((uintptr_t)r == ((uintptr_t)&a[1] | 3));
  __atomic_fetch_and(&r, ~mask, __ATOMIC_SEQ_CST);
  assert(r == &a[1]);

  assert(p == &a[1]);
  return 0;
}
