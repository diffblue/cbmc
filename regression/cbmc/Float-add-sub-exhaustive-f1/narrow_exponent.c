// 2 exponent bits and 7 fraction bits: the exponent difference has
// e + 1 = 3 bits, fewer than the address_bits(f + 4) = 4 bits of the
// clamped distance, so limit_distance has to return it unchanged.
// Every sum and difference must equal the exact result (computed in double)
// rounded once to the small format, in every rounding mode. The sums are
// exact in double.
typedef __CPROVER_floatbv[10][7] sf;
int main()
{
  sf x, y;
  __CPROVER_assume(!__CPROVER_isnanf((float)x) && !__CPROVER_isnanf((float)y));
  int mode;
  __CPROVER_assume(mode >= 0 && mode <= 4);
  __CPROVER_rounding_mode = mode;
  sf z = x + y;
  sf r = (sf)((double)x + (double)y);
  __CPROVER_assert(z == r || (z != z && r != r), "add matches double");
  sf d = x - y;
  sf rd = (sf)((double)x - (double)y);
  __CPROVER_assert(d == rd || (d != d && rd != rd), "sub matches double");
  // == does not distinguish +0 and -0, and the double reference uses the
  // same zero-sign logic, hence check the sign of zero results directly:
  // an exact zero x + y with sign(x) != sign(y) is -0 when rounding
  // downward and +0 otherwise; with sign(x) == sign(y), it has their sign.
  const _Bool sx = __CPROVER_signd((double)x), sy = __CPROVER_signd((double)y);
  const _Bool down = mode == 1;
  __CPROVER_assert(
    z != 0 || __CPROVER_signd((double)z) == (sx == sy ? sx : down),
    "sign of a zero sum");
  __CPROVER_assert(
    d != 0 || __CPROVER_signd((double)d) == (sx != sy ? sx : down),
    "sign of a zero difference");
}
