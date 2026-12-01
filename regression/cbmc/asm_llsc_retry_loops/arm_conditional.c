// An AArch32 retry loop with a conditional instruction (moveq) that writes a
// register that the loop also writes unconditionally first. The temporaries of
// the conditional instruction are written only in some attempts, but they are
// not used outside of it, so that the loop is replaced by its last attempt.
unsigned x;

int main(void)
{
  unsigned r, s, flag;

  x = 5;
  __asm__ volatile(
    "1: mov %2, #0\n"
    " ldrex %0, [%3]\n"
    " cmp %0, #5\n"
    " moveq %2, #1\n"
    " add %0, %0, #1\n"
    " strex %1, %0, [%3]\n"
    " teq %1, #0\n"
    " bne 1b"
    : "=&r"(r), "=&r"(s), "=&r"(flag)
    : "r"(&x)
    : "cc", "memory");
  __CPROVER_assert(flag == 1 && x == 6, "conditional and unconditional write");

  x = 7;
  __asm__ volatile(
    "1: mov %2, #0\n"
    " ldrex %0, [%3]\n"
    " cmp %0, #5\n"
    " moveq %2, #1\n"
    " add %0, %0, #1\n"
    " strex %1, %0, [%3]\n"
    " teq %1, #0\n"
    " bne 1b"
    : "=&r"(r), "=&r"(s), "=&r"(flag)
    : "r"(&x)
    : "cc", "memory");
  __CPROVER_assert(flag == 0 && x == 8, "the conditional write not executed");

  return 0;
}
