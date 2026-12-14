// 3 exponent bits and 1 fraction bit: f + 3 = 4 is a power of two.
// Every sum and difference must equal the exact result (computed in double)
// rounded once to the small format, in every rounding mode but
// round-to-away. The sums are exact in double.
typedef __CPROVER_floatbv[5][1] sf;
int main()
{
  sf x, y;
  __CPROVER_assume(!__CPROVER_isnanf((float)x) && !__CPROVER_isnanf((float)y));
  int mode;
  __CPROVER_assume(mode >= 0 && mode <= 3);
  __CPROVER_rounding_mode = mode;
  sf z = x + y;
  sf r = (sf)((double)x + (double)y);
  __CPROVER_assert(z == r || (z != z && r != r), "add matches double");
  sf d = x - y;
  sf rd = (sf)((double)x - (double)y);
  __CPROVER_assert(d == rd || (d != d && rd != rd), "sub matches double");
}
