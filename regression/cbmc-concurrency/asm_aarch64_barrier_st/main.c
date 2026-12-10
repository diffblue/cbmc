// Store buffering: each thread stores to one variable and then loads the
// other. A dsb with an st option completes the stores before it before any
// later instruction executes, so the loads cannot both read 0. A dmb with an
// st option orders stores only before later stores.
#ifndef BARRIER
#  define BARRIER "dsb ishst"
#endif

int x, y, r1, r2, done;

void t(void)
{
  x = 1;
  __asm__ volatile(BARRIER ::: "memory");
  r1 = y;
  done = 1;
}

int main(void)
{
__CPROVER_ASYNC_1:
  t();
  y = 1;
  __asm__ volatile(BARRIER ::: "memory");
  r2 = x;
  __CPROVER_assume(done);
  __CPROVER_assert(r1 == 1 || r2 == 1, "store buffering");
  return 0;
}
