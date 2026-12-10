// The Intel SDM leaves CF undefined for shl and shr of 8- and 16-bit operands
// by a count of their width or more. The Intel Xeon Platinum 8124M that
// these tests were run on sets it to the last bit shifted out, but CBMC must
// not prove that. For sar by the width, CF is the sign bit.

__attribute__((noinline)) unsigned char carry(unsigned char x, unsigned char n)
{
  unsigned char c;
  __asm__("shlb %%cl, %1" : "=@ccc"(c), "+q"(x) : "c"(n));
  return c;
}

__attribute__((noinline)) unsigned char
carry_shr(unsigned short x, unsigned char n)
{
  unsigned char c;
  __asm__("shrw %%cl, %1" : "=@ccc"(c), "+r"(x) : "c"(n));
  return c;
}

__attribute__((noinline)) unsigned char
carry_sar(unsigned char x, unsigned char n)
{
  unsigned char c;
  __asm__("sarb %%cl, %1" : "=@ccc"(c), "+q"(x) : "c"(n));
  return c;
}

int main(void)
{
  // fails: undefined
  __CPROVER_assert(carry(1, 8) == 1, "shlb by 8");
  __CPROVER_assert(carry(1, 7) == 0, "shlb by 7");
  // fails: undefined
  __CPROVER_assert(carry_shr(0x8000, 16) == 1, "shrw by 16");
  __CPROVER_assert(carry_sar(0x80, 8) == 1, "sarb by 8");
  return 0;
}
