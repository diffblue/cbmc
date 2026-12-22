// A branch, a label, or another memory access after a load-exclusive ends the
// exclusive access region: the load-exclusive is then a plain load, and a
// store-exclusive after it succeeds or fails nondeterministically without
// being atomic with the load. "fails" marks properties that the architecture
// permits to be violated, so CBMC must not prove them.

#ifndef __CPROVER__
#  include <assert.h>
#  define __CPROVER_assert(c, m) assert(c)
#endif

// Linux arm arch_atomic_fetch_add_unless: the branch to 2f leaves the
// exclusive access region
static int fetch_add_unless(int *counter, int a, int u)
{
  int oldval, newval;
  unsigned int tmp;
  __asm__ volatile(
    "1: ldrex %0, [%4]\n"
    " teq %0, %5\n"
    " beq 2f\n"
    " add %1, %0, %6\n"
    " strex %2, %1, [%4]\n"
    " teq %2, #0\n"
    " bne 1b\n"
    "2:"
    : "=&r"(oldval), "=&r"(newval), "=&r"(tmp), "+Qo"(*counter)
    : "r"(counter), "r"(u), "r"(a)
    : "cc");
  return oldval;
}

int m = 5, n = 1;

int main(void)
{
  __CPROVER_assert(fetch_add_unless(&m, 2, 0) == 5, "returns the old value");
  __CPROVER_assert(m == 7, "adds unless equal");
  __CPROVER_assert(fetch_add_unless(&m, 2, 7) == 7, "returns the value");
  __CPROVER_assert(m == 7, "does not add if equal");

  // a store between the load-exclusive and the store-exclusive
  int t;
  unsigned int status;
  __asm__ volatile(
    "ldrex %0, [%2]\n"
    " str %0, [%3]\n"
    " strex %1, %4, [%2]"
    : "=&r"(t), "=&r"(status)
    : "r"(&m), "r"(&n), "r"(8)
    : "memory");
  __CPROVER_assert(n == 7, "plain store");
  __CPROVER_assert((status == 0) == (m == 8), "status matches the store");
#ifdef __CPROVER__
  __CPROVER_assert(status == 0, "store-exclusive succeeds"); // fails
  __CPROVER_assert(status == 1, "store-exclusive fails");    // fails
#endif

  // a push and a pop between the load-exclusive and the store-exclusive
  __asm__ volatile(
    "ldrex %0, [%2]\n"
    " push {%0}\n"
    " pop {%0}\n"
    " strex %1, %3, [%2]"
    : "=&r"(t), "=&r"(status)
    : "r"(&n), "r"(9)
    : "memory");
  __CPROVER_assert(t == 7, "pushed and popped");
  __CPROVER_assert((status == 0) == (n == 9), "status matches the push");

  return 0;
}
