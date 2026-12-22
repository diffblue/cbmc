// GCC assumes that the instructions read all inputs before they write an
// output without the earlyclobber modifier '&', and that they do not change
// input-only operands: it may allocate such an output to the register of an
// input or of the address of a memory operand, and two inputs with the same
// value to one register. Statements that do not meet these assumptions are
// approximated. "violated" marks properties that the native code of GCC 13 on
// x86-64 violates at -O2.

__attribute__((noinline)) int no_earlyclobber(int c)
{
  int a, b;
  __asm__("movl $1, %0\n\tmovl %2, %1" : "=r"(a), "=r"(b) : "r"(c));
  return b + 0 * a;
}

__attribute__((noinline)) int earlyclobber(int c)
{
  int a, b;
  __asm__("movl $1, %0\n\tmovl %2, %1" : "=&r"(a), "=r"(b) : "r"(c));
  return b + 0 * a;
}

__attribute__((noinline)) int input_write(int x)
{
  int a;
  __asm__("incl %1\n\tmovl %2, %0" : "=r"(a) : "r"(x), "r"(x) : "cc");
  return a;
}

__attribute__((noinline)) long shared_address(long *p)
{
  long r;
  __asm__("addq $8, %0\n\tmovq %2, %1" : "+r"(p), "=r"(r) : "m"(*p) : "cc");
  return r;
}

__attribute__((noinline)) int other_width(int x, long *p)
{
  // x and the address of *p differ in width, so GCC does not give them one
  // register
  long r;
  __asm__("addl $8, %0\n\tmovq %2, %1" : "+r"(x), "=r"(r) : "m"(*p) : "cc");
  return x + (int)r;
}

__attribute__((noinline)) int loop(int x)
{
  int a;
  __asm__("movl $2, %%ecx\n"
          "1: movl %1, %%eax\n\t"
          "movl %%eax, %0\n\t"
          "decl %%ecx\n\t"
          "jnz 1b"
          : "=r"(a)
          : "r"(x)
          : "eax", "ecx", "cc");
  return a;
}

int main(void)
{
  long v[2] = {1, 2}, w[2] = {1, 2};
  // violated
  __CPROVER_assert(no_earlyclobber(7) == 7, "no earlyclobber");
  __CPROVER_assert(earlyclobber(7) == 7, "earlyclobber");
  // violated
  __CPROVER_assert(input_write(7) == 7, "input write");
  // violated
  __CPROVER_assert(shared_address(v) == 1, "address in the output register");
  __CPROVER_assert(other_width(1, w) == 10, "different widths");
  __CPROVER_assert(loop(3) == 3, "read after write in a loop");
  return 0;
}
