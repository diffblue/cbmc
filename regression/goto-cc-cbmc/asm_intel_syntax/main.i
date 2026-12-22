// Inline assembly in Intel syntax, selected with -masm=intel: the destination
// is the first operand.

__attribute__((noinline)) int masm(int a, int b)
{
  // with -masm=intel: a -= b; in AT&T syntax: b -= a
  __asm__("sub %0, %1" : "+r"(a), "+r"(b) : : "cc");
  return a;
}

int main(void)
{
  __CPROVER_assert(masm(10, 3) == 10, "AT&T syntax");
  return 0;
}
