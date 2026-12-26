// Store buffering: each thread stores to one variable and then loads the
// other. On x86, a store may be delayed beyond a later load, unless a fence
// that orders stores before later loads (mfence) separates them. lfence
// and sfence do not, and x86 hardware exhibits r0 == 0 && r1 == 0 with
// either of them.
#if defined(LFENCE)
#  define FENCE "lfence"
#  define KINDS "RRfence", "RWfence"
#elif defined(SFENCE)
#  define FENCE "sfence"
#  define KINDS "WWfence"
#else
#  define FENCE "mfence"
#  define KINDS "WWfence", "RRfence", "RWfence", "WRfence"
#endif

int x, y, r0, r1, done;

void t0(void)
{
  x = 1;
#ifdef __GNUC__
  __asm__ volatile(FENCE ::: "memory");
#else
  __CPROVER_fence(KINDS);
#endif
  r0 = y;
  done = 1;
}

int main(void)
{
__CPROVER_ASYNC_1:
  t0();
  y = 1;
#ifdef __GNUC__
  __asm__ volatile(FENCE ::: "memory");
#else
  __CPROVER_fence(KINDS);
#endif
  r1 = x;
  __CPROVER_assume(done);
  __CPROVER_assert(!(r0 == 0 && r1 == 0), "store buffering");
  return 0;
}
