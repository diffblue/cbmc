// Immediates and displacements as GCC prints and GAS reads them: %n prints
// the negated constant; 0x, 0b, and a leading 0 select hexadecimal, binary,
// and octal. The expected values were observed on x86-64 hardware.

__attribute__((noinline)) int negated(int x)
{
  __asm__("addl $%n1, %0" : "+r"(x) : "i"(5) : "cc");
  return x;
}

__attribute__((noinline)) int octal(int x)
{
  __asm__("addl $010, %0" : "+r"(x) : : "cc");
  return x;
}

__attribute__((noinline)) int binary_and_hex(int x)
{
  __asm__("addl $0b101, %0\n\t"
          "addl $0x10, %0\n\t"
          "addl $0, %0"
          : "+r"(x)
          :
          : "cc");
  return x;
}

__attribute__((noinline)) int octal_displacement(const int *p)
{
  int r;
  __asm__("movl 010(%1), %0" : "=r"(r) : "r"(p), "m"(*(const int(*)[8])p));
  return r;
}

__attribute__((noinline)) int negated_displacement(const int *p)
{
  int r;
  __asm__("movl %n2(%1), %0"
          : "=r"(r)
          : "r"(p), "i"(-12), "m"(*(const int(*)[8])p));
  return r;
}

int main(void)
{
  int a[8] = {0, 1, 2, 3, 4, 5, 6, 7};
  __CPROVER_assert(negated(0) == -5, "%n negates");
  __CPROVER_assert(octal(0) == 8, "$010 is octal");
  __CPROVER_assert(binary_and_hex(0) == 21, "0b and 0x");
  __CPROVER_assert(octal_displacement(a) == 2, "010(%1) is octal");
  __CPROVER_assert(negated_displacement(a) == 3, "%n in a displacement");
  return 0;
}
