// Retry loops (AArch32) whose branch is taken only if the store-exclusive
// fails, in other forms than bne after teq or cmp of the status with 0: they
// are replaced by their last attempt, so that they need no unwinding.
unsigned x;

int main(void)
{
  unsigned r, s;

  x = 0;
  __asm__ volatile(
    "1: ldrex %0, [%2]\n"
    " add %0, %0, #1\n"
    " strex %1, %0, [%2]\n"
    " cmp %1, #1\n"
    " beq 1b"
    : "=&r"(r), "=&r"(s)
    : "r"(&x)
    : "cc", "memory");
  __CPROVER_assert(x == 1 && s == 0, "cmp #1, beq");

  __asm__ volatile(
    "1: ldrex %0, [%2]\n"
    " add %0, %0, #1\n"
    " strex %1, %0, [%2]\n"
    " tst %1, #1\n"
    " bne 1b"
    : "=&r"(r), "=&r"(s)
    : "r"(&x)
    : "cc", "memory");
  __CPROVER_assert(x == 2 && s == 0, "tst #1, bne");

  return 0;
}
