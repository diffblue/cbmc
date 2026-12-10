// AArch64 retry loops of load-exclusive/store-exclusive sequences that are
// not replaced by their last attempt, as an attempt that takes the branch
// may have an effect or the branch may be taken although the store succeeded.
unsigned long x, y;
unsigned long nondet_ulong(void);

int main(void)
{
  unsigned long r, q;
  unsigned int s;

  // D: the branch retries when the loaded value is odd, not when the store
  // fails, so the loop does not exit for odd values
  x = nondet_ulong();
  __asm__ volatile(
    "1: ldxr %0, [%2]\n"
    " stxr %w1, %0, [%2]\n"
    " tbnz %0, #0, 1b"
    : "=&r"(r), "=&r"(s)
    : "r"(&x)
    : "memory");
  __CPROVER_assert(s == 0, "D: retry on the loaded data"); // fails

  // J: the second branch re-runs the first exclusive pair, which stored
  x = 1;
  y = 1;
  __asm__ volatile(
    "1: ldxr %0, [%3]\n"
    " add %0, %0, #1\n"
    " stxr %w2, %0, [%3]\n"
    " cbnz %w2, 1b\n"
    " ldxr %1, [%4]\n"
    " add %1, %1, #1\n"
    " stxr %w2, %1, [%4]\n"
    " cbnz %w2, 1b"
    : "=&r"(r), "=&r"(q), "=&r"(s)
    : "r"(&x), "r"(&y)
    : "memory");
  __CPROVER_assert(x == 2 && y == 2, "J: second retry"); // fails

  // K: the loop has an exit to a label of asm goto
  x = 1;
  __asm__ goto(
    "1: ldr x9, [%0]\n"
    " cbz x9, %l[zero]\n"
    " ldxr x9, [%0]\n"
    " add x9, x9, #1\n"
    " stxr w10, x9, [%0]\n"
    " cbnz w10, 1b"
    :
    : "r"(&x)
    : "x9", "x10", "memory"
    : zero);
  __CPROVER_assert(x == 2, "K: asm goto exit");
zero:
  return 0;
}
