// A branch, a label, or another memory access after a load-exclusive ends the
// exclusive access region: the load-exclusive is then a plain load, and a
// store-exclusive after it succeeds or fails nondeterministically without
// being atomic with the load. "fails" marks properties that the architecture
// permits to be violated, so CBMC must not prove them.

// Linux arm64 __cmpwait_case_32: the load-exclusive only arms the monitor for
// wfe, and there is no store-exclusive
static void cmpwait(volatile void *ptr, unsigned long val)
{
  unsigned long tmp;
  __asm__ volatile(
    "sevl\n"
    " wfe\n"
    " ldxr %w[tmp], %[v]\n"
    " eor %w[tmp], %w[tmp], %w[val]\n"
    " cbnz %w[tmp], 1f\n"
    " wfe\n"
    "1:"
    : [tmp] "=&r"(tmp), [v] "+Q"(*(unsigned int *)ptr)
    : [val] "r"(val));
}

// Linux arm64 __ll_sc__cmpxchg_case_64, without barriers: the branch to 2f
// leaves the exclusive access region
static unsigned long
cmpxchg(unsigned long *ptr, unsigned long old, unsigned long new)
{
  unsigned long tmp, oldval;
  __asm__ volatile(
    "1: ldxr %[oldval], %[v]\n"
    " eor %[tmp], %[oldval], %[old]\n"
    " cbnz %[tmp], 2f\n"
    " stxr %w[tmp], %[new], %[v]\n"
    " cbnz %w[tmp], 1b\n"
    "2:"
    : [tmp] "=&r"(tmp), [oldval] "=&r"(oldval), [v] "+Q"(*ptr)
    : [old] "r"(old), [new] "r"(new)
    : "memory");
  return oldval;
}

unsigned int flag = 3;
unsigned long m = 5, n = 1;

int main(void)
{
  cmpwait(&flag, 3);
  __CPROVER_assert(flag == 3, "cmpwait does not write");

  __CPROVER_assert(cmpxchg(&m, 5, 7) == 5, "cmpxchg returns the old value");
  __CPROVER_assert(m == 7, "cmpxchg stores if equal");
  __CPROVER_assert(cmpxchg(&m, 3, 9) == 7, "cmpxchg returns the value");
  __CPROVER_assert(m == 7, "cmpxchg does not store if different");

  // a store between the load-exclusive and the store-exclusive
  unsigned long t;
  unsigned int status;
  __asm__ volatile(
    "ldxr %0, [%2]\n"
    " str %0, [%3]\n"
    " stxr %w1, %4, [%2]"
    : "=&r"(t), "=&r"(status)
    : "r"(&m), "r"(&n), "r"(8ul)
    : "memory");
  __CPROVER_assert(n == 7, "plain store");
  __CPROVER_assert((status == 0) == (m == 8), "status matches the store");
  __CPROVER_assert(status == 0, "store-exclusive succeeds"); // fails
  __CPROVER_assert(status == 1, "store-exclusive fails");    // fails

  return 0;
}
