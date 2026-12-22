// Inline assembly that switches to Intel syntax with .intel_syntax: the
// destination is the first operand.

__attribute__((noinline)) int directive(int a, int b)
{
  // a -= b
  __asm__(".intel_syntax noprefix\n\t"
          "sub %0, %1\n\t"
          ".att_syntax prefix"
          : "+r"(a), "+r"(b)
          :
          : "cc");
  return a;
}

int main(void)
{
  __CPROVER_assert(directive(10, 3) == 10, "AT&T syntax");
  return 0;
}
