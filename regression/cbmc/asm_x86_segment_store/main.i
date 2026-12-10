// Segment-relative accesses: the segment base is not modeled. With a base of
// zero, as for %gs in x86-64 Linux user space, a store to a C lvalue writes
// it.

int x;
int y;

int main(void)
{
  x = 0;
  __asm__ volatile("movl $5, %%gs:%0" : "=m"(x));
  // fails: x is 5 on x86-64 Linux
  __CPROVER_assert(x == 0, "segment store dropped");

  // a store that, by GCC's operand contract, changes no C object
  y = 0;
  __asm__ volatile("movl $5, %%gs:0x10" : : : "cc");
  __CPROVER_assert(y == 0, "store to the environment");

  // the "memory" clobber declares that the store may change any object
  __asm__ volatile("movl $5, %%gs:0x10" : : : "memory");
  // fails
  __CPROVER_assert(y == 0, "store to memory");

  // a load is nondeterministic
  int r;
  __asm__ volatile("movl %%fs:0x28, %0" : "=r"(r));
  // fails
  __CPROVER_assert(r == 0, "segment load");
  return 0;
}
