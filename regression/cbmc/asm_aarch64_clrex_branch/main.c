// Whether the exclusive monitor is cleared depends on the path through the
// statement: a store-exclusive after a clrex that a branch skips may succeed.
// "fails" marks properties that are violated on hardware, so CBMC must not
// prove them.
unsigned long m = 1;

int main(void)
{
  unsigned long t;
  unsigned int status;
  unsigned long skip = 1;

  // sets the exclusive monitor
  __asm__ volatile("ldxr %0, [%1]" : "=r"(t) : "r"(&m) : "memory");

  // the branch skips the clrex
  __asm__ volatile("cbnz %3, 1f\n clrex\n1: stxr %w0, %2, [%1]"
                   : "=&r"(status)
                   : "r"(&m), "r"(42ul), "r"(skip)
                   : "memory");
  __CPROVER_assert(status == 1 && m == 1, "skipped clrex"); // fails
  __CPROVER_assert((status == 0) == (m == 42), "status matches the store");

  return 0;
}
