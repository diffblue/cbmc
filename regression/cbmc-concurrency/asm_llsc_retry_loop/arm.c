// A retry loop that writes flag only in the attempts that load 5, so that it
// remains a loop: if the other thread changes x between two attempts, the
// attempt that succeeds may load 7 while an earlier attempt set flag.
unsigned x = 5, flag, done;

void t(void)
{
  unsigned r, s;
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
}

int main(void)
{
__CPROVER_ASYNC_1:
  t(), done = 1;
  x = 7;
  __CPROVER_assume(done);
  __CPROVER_assert(
    !(flag == 1 && x == 8), "flag of an earlier attempt"); // fails
  __CPROVER_assert(x == 7 || x == 8, "x is 7 or 8");
  return 0;
}
