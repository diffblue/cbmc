int main(void)
{
  // a lock prefix on a line of its own, followed by an instruction that
  // takes it
  int x = 0;
  asm volatile("lock\n\tincl %0" : "+m"(x));
  __CPROVER_assert(x == 0, "locked increment"); // fails

  // the lock prefix is not modeled, even if the instruction it prefixes is
  // (which makes the instruction invalid)
  asm volatile("lock; nop");

  return 0;
}
