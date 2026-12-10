// An input operand narrower than its register leaves the bits of the register
// above its width unspecified. These bits are read here through an output tied
// to the input, by the name of the register, by %h, by an instruction that
// reads the register implicitly, and as an output that shares the register.
// "fails" marks properties that do not hold for all register allocations;
// "violated" those that GCC 13 -O0 or -O2 code violates on x86-64.

__attribute__((noinline)) int tied(signed char c)
{
  int r;
  __asm__("addl $1, %0" : "=r"(r) : "0"(c) : "cc");
  return r;
}

__attribute__((noinline)) unsigned long tied_int(long y)
{
  unsigned long r;
  __asm__("addq $0, %0" : "=r"(r) : "0"((int)y) : "cc");
  return r;
}

__attribute__((noinline)) unsigned long by_name(long y)
{
  unsigned long r;
  __asm__("movq %%rdx, %0" : "=r"(r) : "d"((int)y));
  return r;
}

__attribute__((noinline)) unsigned by_name_char(int y)
{
  unsigned r;
  __asm__("movl %%ecx, %0" : "=r"(r) : "c"((signed char)y));
  return r;
}

__attribute__((noinline)) unsigned high_byte(unsigned x)
{
  unsigned char r;
  __asm__("movb %h1, %0" : "=q"(r) : "Q"((unsigned char)x));
  return r;
}

__attribute__((noinline)) int implicit(int x)
{
  int r;
  // cwtl reads %ax
  __asm__("cwtl" : "=a"(r) : "a"((unsigned char)x));
  return r;
}

__attribute__((noinline)) unsigned shared_output(unsigned x)
{
  unsigned r;
  __asm__("" : "=r"(r) : "0"((unsigned char)x));
  return r;
}

__attribute__((noinline)) unsigned char narrow(void)
{
  unsigned char r;
  __asm__("addb $1, %b0" : "=q"(r) : "0"((unsigned char)5) : "cc");
  return r;
}

int main(void)
{
  // fails, violated at -O2: GCC sign-extends c
  __CPROVER_assert(tied(-1) == 256, "tied char input zero-extended");
  // fails, violated at -O0: GCC sign-extends the int
  __CPROVER_assert(tied_int(-1) == 0xffffffffUL, "tied int input zero-extended");
  // fails: GCC need not zero-extend
  __CPROVER_assert(by_name(-1) == 0xffffffffUL, "fixed int input zero-extended");
  // fails, violated
  __CPROVER_assert(by_name_char(-1) == 0xffu, "fixed char input zero-extended");
  // fails, violated: %h reads bits 8 to 15 of the register
  __CPROVER_assert(high_byte(0x1234) == 0, "high byte of a char is 0");
  // fails: GCC need not zero-extend
  __CPROVER_assert(implicit(0x80) == 0x80, "cwtl of a zero-extended char");
  // fails, violated
  __CPROVER_assert(shared_output(0x1ff) == 0xff, "output zero-extended");
  // holds: no bits above the width of the input are read
  __CPROVER_assert(narrow() == 6, "narrow access");
  return 0;
}
