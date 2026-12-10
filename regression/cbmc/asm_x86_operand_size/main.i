// The operand size of an x86 instruction is given by its suffix or by a
// register operand other than the count of a shift; GAS does not see the C
// type of a memory operand. The statements without a suffix and without such
// a register operand are approximated. The expected values of the others were
// observed on x86-64 hardware.

__attribute__((noinline)) unsigned shl_mem(unsigned x, unsigned char n)
{
  __asm__("shl %%cl, %0" : "+m"(x) : "c"(n) : "cc");
  return x;
}

__attribute__((noinline)) unsigned long add_mem(unsigned long x)
{
  __asm__("add $1, %0" : "+m"(x) : : "cc");
  return x;
}

__attribute__((noinline)) unsigned movzx_mem(unsigned short s)
{
  unsigned r;
  __asm__("movzx %1, %0" : "=r"(r) : "m"(s));
  return r;
}

__attribute__((noinline)) unsigned shll_mem(unsigned x, unsigned char n)
{
  __asm__("shll %%cl, %0" : "+m"(x) : "c"(n) : "cc");
  return x;
}

__attribute__((noinline)) unsigned shl_reg(unsigned x, unsigned char n)
{
  __asm__("shl %%cl, %0" : "+r"(x) : "c"(n) : "cc");
  return x;
}

__attribute__((noinline)) unsigned long add_reg_mem(unsigned long x)
{
  unsigned long one = 1;
  __asm__("add %1, %0" : "+m"(x) : "r"(one) : "cc");
  return x;
}

int main(void)
{
  // the size of the count register (8 bits)
  __CPROVER_assert(shl_mem(0x101, 4) == 0x110, "shl as 8-bit");
  // the size of the C type (64 bits); GAS uses 32 bits
  __CPROVER_assert(add_mem(0xffffffffUL) == 0x100000000UL, "add as 64-bit");
  // the size of the C type (16 bits); GAS uses 8 bits
  __CPROVER_assert(movzx_mem(0x1234) == 0x1234, "movzx as 16-bit");
  __CPROVER_assert(shll_mem(0x101, 4) == 0x1010, "shll");
  __CPROVER_assert(shl_reg(0x101, 4) == 0x1010, "shl of a register");
  __CPROVER_assert(add_reg_mem(0xffffffffUL) == 0x100000000UL, "add register");
  return 0;
}
