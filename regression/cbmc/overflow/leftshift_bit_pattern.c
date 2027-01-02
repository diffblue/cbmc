// C89 3.3.7 specifies the value of E1 << E2 for an unsigned E1 only; for a
// signed E1, the result is E1 left-shifted E2 bit positions. cbmc flags the
// shift of a negative value or of a 1 into or beyond the sign bit, and the
// result is the shifted bit pattern, the value that gcc and clang give.

int sign_bit_only(int x)
{
  return x << 31;
}

int sign_bit_and_value_bit(int x)
{
  return x << 30;
}

int out_of_the_type(int x)
{
  return x << 31;
}

int value_bits_only(int x)
{
  return x << 30;
}

int negative(int x)
{
  return x << 1;
}

int main()
{
  int a, b, c, d, e;
  int ra, rb, rc, rd, re;

  // nondeterministic operands, so that the solver computes the shifts
  __CPROVER_assume(a == 0 || a == 1);
  __CPROVER_assume(b == 0 || b == 3);
  __CPROVER_assume(c == 0 || c == 2);
  __CPROVER_assume(d == 0 || d == 1);
  __CPROVER_assume(e == 0 || e == -1);

  ra = sign_bit_only(a);
  rb = sign_bit_and_value_bit(b);
  rc = out_of_the_type(c);
  rd = value_bits_only(d);
  re = negative(e);

  __CPROVER_assert(a != 1 || ra == -2147483647 - 1, "1 << 31 == INT_MIN");
  __CPROVER_assert(b != 3 || rb == -1073741824, "3 << 30 == -2^30");
  __CPROVER_assert(c != 2 || rc == 0, "2 << 31 == 0");
  __CPROVER_assert(d != 1 || rd == 1073741824, "1 << 30 == 2^30");
  __CPROVER_assert(e != -1 || re == -2, "-1 << 1 == -2");
  return 0;
}
