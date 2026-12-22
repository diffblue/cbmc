// A load-exclusive/store-exclusive sequence is atomic; plain loads and
// stores are not.
unsigned x, y, z, done;

// compare and swap with a conditional store-exclusive, as in Linux
unsigned cmpxchg(unsigned *p, unsigned old, unsigned new)
{
  unsigned res, prev;
  __asm__ volatile(
    "ldrex %1, [%2]\n"
    " mov %0, #0\n"
    " teq %1, %3\n"
    " it eq\n"
    " strexeq %0, %4, [%2]"
    : "=&r"(res), "=&r"(prev)
    : "r"(p), "r"(old), "r"(new)
    : "cc", "memory");
  __CPROVER_assume(res == 0);
  return prev;
}

void t(void)
{
  unsigned tmp, status;
  __asm__ volatile(
    "1: ldrex %0, [%2]\n"
    " add %0, %0, #1\n"
    " strex %1, %0, [%2]\n"
    " teq %1, #0\n"
    " bne 1b"
    : "=&r"(tmp), "=&r"(status)
    : "r"(&x)
    : "cc", "memory");
  __asm__ volatile(
    "ldr %0, [%1]\n"
    " add %0, %0, #1\n"
    " str %0, [%1]"
    : "=&r"(tmp)
    : "r"(&y)
    : "memory");
  unsigned old = z;
  __CPROVER_assume(cmpxchg(&z, old, old + 1) == old);
}

int main(void)
{
__CPROVER_ASYNC_1:
  t(), done = 1;
  t();
  __CPROVER_assume(done);
  __CPROVER_assert(x == 2, "ll/sc increment");
  __CPROVER_assert(y == 2, "plain increment"); // fails
  __CPROVER_assert(z == 2, "compare and swap increment");
  return 0;
}
