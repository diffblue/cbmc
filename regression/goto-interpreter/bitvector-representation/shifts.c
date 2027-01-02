#ifndef __clang__
unsigned char __builtin_rotateright8(unsigned char, unsigned char);
#endif

int main()
{
  int n = 1;
  long long s = -1;
  long long r1 = s << n;
  __CPROVER_assert(r1 == -2, "signed 64-bit shl of negative");
  int si = -1;
  int r3 = si << n;
  __CPROVER_assert(r3 == -2, "signed 32-bit shl of negative");
  unsigned long long u = 1;
  int m = 63;
  unsigned long long r2 = u << m;
  __CPROVER_assert(r2 > 0, "unsigned 64-bit shl into top bit");

  unsigned char c = 0xcf;
  int d = 5;
  unsigned char r4 = __builtin_rotateright8(c, d);
  __CPROVER_assert(r4 == 0x7e, "8-bit rotation to the right");

  long long neg = -5;
  int zero = 0;
  long long r5 = neg >> zero;
  __CPROVER_assert(r5 == -5, "signed 64-bit shr of negative by 0");

  return 0;
}
