// A load-exclusive, then a strexeq that does not execute and a strexne that
// does, which hardware makes atomic with the load-exclusive. The statement is
// approximated.
unsigned x, done;

void two_stores(unsigned nz)
{
  unsigned tmp, status;
  __asm__ volatile(
    "ldrex %0, [%2]\n"
    " add %0, %0, #1\n"
    " cmp %3, #0\n"
    " ite eq\n"
    " strexeq %1, %0, [%2]\n"
    " strexne %1, %0, [%2]"
    : "=&r"(tmp), "=&r"(status)
    : "r"(&x), "r"(nz)
    : "cc", "memory");
  __CPROVER_assume(status == 0);
}

int main(void)
{
__CPROVER_ASYNC_1:
  two_stores(1), done = 1;
  two_stores(1);
  __CPROVER_assume(done);
  __CPROVER_assert(x == 2, "two store-exclusives");
  return 0;
}
