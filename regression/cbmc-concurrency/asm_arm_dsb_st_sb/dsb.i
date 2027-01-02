// Store buffering: each thread stores to one variable and then loads the
// other. A dsb ishst separates the store from the load. Preprocessed input, as
// preprocessing for --arch arm64 may fail on hosts of other architectures.
int x, y, r0, r1, done;

void t0(void)
{
  x = 1;
  __asm__ volatile("dsb ishst" ::: "memory");
  r0 = y;
  done = 1;
}

int main(void)
{
__CPROVER_ASYNC_1:
  t0();
  y = 1;
  __asm__ volatile("dsb ishst" ::: "memory");
  r1 = x;
  __CPROVER_assume(done);
  __CPROVER_assert(!(r0 == 0 && r1 == 0), "store buffering");
  return 0;
}
