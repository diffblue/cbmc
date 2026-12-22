// Operand modifiers of immediate operands: %c prints the constant like a
// plain reference, and %w and %x print the constant 0 as wzr and xzr. Other
// modifiers, such as %n, which prints the negated constant, are not
// interpreted. "fails" marks properties that are violated on hardware, so
// CBMC must not prove them.
int main(void)
{
  unsigned long a = 100, r;

  __asm__("add %0, %1, #%n2" : "=r"(r) : "r"(a), "i"(5));
  __CPROVER_assert(r == 105, "add #%n2 adds 5"); // fails

  __asm__("add %0, %1, #%2" : "=r"(r) : "r"(a), "i"(5));
  __CPROVER_assert(r == 105, "add #%2");

  __asm__("add %0, %1, %c2" : "=r"(r) : "r"(a), "i"(5));
  __CPROVER_assert(r == 105, "add %c2");

  __asm__("orr %0, %1, %x2" : "=r"(r) : "r"(a), "i"(0));
  __CPROVER_assert(r == 100, "orr with xzr");

  r = 1;
  __asm__("mov %w0, %w1" : "+r"(r) : "i"(0));
  __CPROVER_assert(r == 0, "mov from wzr");

  return 0;
}
