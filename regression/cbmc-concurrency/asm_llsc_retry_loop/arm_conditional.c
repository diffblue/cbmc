// A retry loop that writes flag in every attempt, unconditionally and then
// conditionally (moveq), so that it is replaced by its last attempt: flag
// tells whether the attempt that succeeds loaded 5, also if the other thread
// changes x between two attempts.
unsigned x = 5, flag, done;

void t(void)
{
  unsigned r, s;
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
}

int main(void)
{
__CPROVER_ASYNC_1:
  t(), done = 1;
  x = 7;
  __CPROVER_assume(done);
  __CPROVER_assert(!(flag == 1 && x == 8), "flag of the last attempt");
  __CPROVER_assert(!(flag == 1 && x == 7), "x written after t");  // fails
  __CPROVER_assert(!(flag == 0 && x == 8), "x written before t"); // fails
  return 0;
}
