// Retry loops (AArch64) whose branch is taken only if the store-exclusive
// fails, in other forms than cbnz of the status: they are replaced by their
// last attempt, so that they need no unwinding.
unsigned long x;

int main(void)
{
  unsigned long r;
  unsigned int s;

  x = 0;
  __asm__ volatile(
    "1: ldxr %0, [%2]\n"
    " add %0, %0, #1\n"
    " stxr %w1, %0, [%2]\n"
    " tbnz %w1, #0, 1b"
    : "=&r"(r), "=&r"(s)
    : "r"(&x)
    : "memory");
  __CPROVER_assert(x == 1 && s == 0, "tbnz");

  __asm__ volatile(
    "1: ldxr %0, [%2]\n"
    " add %0, %0, #1\n"
    " stxr %w1, %0, [%2]\n"
    " cmp %w1, #0\n"
    " b.ne 1b"
    : "=&r"(r), "=&r"(s)
    : "r"(&x)
    : "memory", "cc");
  __CPROVER_assert(x == 2 && s == 0, "cmp #0, b.ne");

  __asm__ volatile(
    "1: ldxr %0, [%2]\n"
    " add %0, %0, #1\n"
    " stxr %w1, %0, [%2]\n"
    " cmp %w1, #1\n"
    " b.eq 1b"
    : "=&r"(r), "=&r"(s)
    : "r"(&x)
    : "memory", "cc");
  __CPROVER_assert(x == 3 && s == 0, "cmp #1, b.eq");

  __asm__ volatile(
    "1: ldxr %0, [%2]\n"
    " add %0, %0, #1\n"
    " stxr %w1, %0, [%2]\n"
    " tst %w1, #1\n"
    " b.ne 1b"
    : "=&r"(r), "=&r"(s)
    : "r"(&x)
    : "memory", "cc");
  __CPROVER_assert(x == 4 && s == 0, "tst #1, b.ne");

  __asm__ volatile(
    "1: ldxr %0, [%2]\n"
    " add %0, %0, #1\n"
    " stxr %w1, %0, [%2]\n"
    " cmp %w1, #1\n"
    " b.hs 1b"
    : "=&r"(r), "=&r"(s)
    : "r"(&x)
    : "memory", "cc");
  __CPROVER_assert(x == 5 && s == 0, "cmp #1, b.hs");

  return 0;
}
