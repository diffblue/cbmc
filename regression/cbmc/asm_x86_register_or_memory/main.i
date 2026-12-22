// For an operand whose constraint allows a register and memory ("rm", "g"),
// GCC chooses either (GCC 13 chooses a register for a global at -O0 and the
// global's memory at -O2), and the effect of the instructions may depend on
// the choice. "fails" marks properties that do not hold for all choices.

long gx = -1;
long gy = -1;

struct s
{
  unsigned word, next;
};

__attribute__((noinline)) int bit(struct s *p, unsigned nr)
{
  unsigned char r;
  __asm__("btl %2, %1\n\tsetc %0" : "=q"(r) : "rm"(p->word), "r"(nr) : "cc");
  return r;
}

__attribute__((noinline)) int rvalue(int x)
{
  int r;
  __asm__("movl %1, %0" : "=r"(r) : "rm"(x + 1));
  return r;
}

__attribute__((noinline)) unsigned long immediate(unsigned long x)
{
  __asm__("addq %1, %0" : "+r"(x) : "g"(-1) : "cc");
  return x;
}

int main(void)
{
  // a 32-bit write clears the upper half of a register, not of memory
  __asm__("movl $1, %k0" : "+rm"(gx));
  // fails
  __CPROVER_assert(gx == 1, "register");
  // fails
  __CPROVER_assert(gx == 0xffffffff00000001L, "memory");
  __CPROVER_assert(gx == 1 || gx == 0xffffffff00000001L, "register or memory");

  // in memory, the bit offset addresses a bit string beyond the operand
  static struct s v = {0, 1};
  int b = bit(&v, 32);
  // fails
  __CPROVER_assert(b == 0, "bit 0 of word");
  // fails
  __CPROVER_assert(b == 1, "bit 0 of next");
  __CPROVER_assert(b == 0 || b == 1, "bit of word or next");

  __CPROVER_assert(rvalue(1) == 2, "rvalue in register or memory");

  // as an immediate, -1 is sign-extended to 64 bits; the register would not
  // even be accepted by the assembler (addq %edx, %rax)
  // fails
  __CPROVER_assert(immediate(1) == 0x100000000UL, "immediate zero-extended");

  // GCC may choose any alternative
  __asm__("movl $1, %k0" : "+r,m"(gy));
  // fails
  __CPROVER_assert(gy == 1, "first alternative");
  return 0;
}
