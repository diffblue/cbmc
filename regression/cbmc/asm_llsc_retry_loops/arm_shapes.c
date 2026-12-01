// AArch32 retry loops of load-exclusive/store-exclusive sequences that are
// not replaced by their last attempt, as an attempt that takes the branch
// may have an effect or the branch may be taken although the store succeeded.
unsigned x;

int main(void)
{
  unsigned r, s, flag;

  // E: flag is written only in the attempts that load 5, so its value may
  // come from an earlier attempt (if another thread changes x)
  x = 5;
  flag = 0;
  __asm__ volatile(
    "1: ldrex %0, [%3]\n"
    " cmp %0, #5\n"
    " moveq %2, #1\n"
    " add %0, %0, #1\n"
    " strex %1, %0, [%3]\n"
    " teq %1, #0\n"
    " bne 1b"
    : "=&r"(r), "=&r"(s), "+&r"(flag)
    : "r"(&x)
    : "cc", "memory");
  __CPROVER_assert(flag == 1 && x == 6, "E: conditional write");

  // H: cmpeq after teq sets the flags when the store succeeded, so that bne
  // retries after a successful store unless the stored value is 0: the first
  // attempt stores 0xffffffff, the second 0
  x = 0xfffffffe;
  __asm__ volatile(
    "1: ldrex %0, [%2]\n"
    " add %0, %0, #1\n"
    " strex %1, %0, [%2]\n"
    " teq %1, #0\n"
    " cmpeq %0, #0\n"
    " bne 1b"
    : "=&r"(r), "=&r"(s)
    : "r"(&x)
    : "cc", "memory");
  __CPROVER_assert(x == 0, "H: cmpeq after teq");
  __CPROVER_assert(x != 0, "H: x != 0"); // fails, as x is 0

  return 0;
}
