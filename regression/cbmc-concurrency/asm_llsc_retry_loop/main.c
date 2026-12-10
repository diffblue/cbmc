// A retry loop that reads y before its exclusive pair and stores that value
// to x. The loop is replaced by its last attempt, whose read of y is not
// ordered with the other thread's writes: every value that y takes may end
// up in x.
unsigned long x, y, done;

void t(void)
{
  unsigned long tmp, old;
  unsigned int status;
  __asm__ volatile(
    "1: ldr %1, [%4]\n"
    " ldxr %0, [%3]\n"
    " stxr %w2, %1, [%3]\n"
    " cbnz %w2, 1b"
    : "=&r"(old), "=&r"(tmp), "=&r"(status)
    : "r"(&x), "r"(&y)
    : "memory");
}

int main(void)
{
__CPROVER_ASYNC_1:
  t(), done = 1;
  y = 1;
  y = 2;
  __CPROVER_assume(done);
  __CPROVER_assert(x != 0, "x is not 0"); // fails
  __CPROVER_assert(x != 1, "x is not 1"); // fails
  __CPROVER_assert(x != 2, "x is not 2"); // fails
  __CPROVER_assert(x <= 2, "x is at most 2");
  return 0;
}
