// Instructions and forms of the AArch32 semantics, each case in a function of
// its own; a target attribute marks cases that exist in one instruction set
// only. "fails" marks properties that the architecture permits to be
// violated, so CBMC must not prove them.

unsigned nondet_unsigned(void);

// The width qualifiers .w and .n exist in unified syntax only, so that the
// add does not set the flags.
__attribute__((target("thumb"), noinline)) static void width_qualifiers(void)
{
  unsigned x = nondet_unsigned(), r;
  __asm__("cmp %1, %1\n add.w %0, %1, #1\n beq.n 1f\n mov %0, #7\n1:"
          : "=&r"(r)
          : "r"(x)
          : "cc");
  __CPROVER_assert(r == x + 1, "add.w");
}

int main(void)
{
  width_qualifiers();
  return 0;
}
