int main()
{
  int c;
  unsigned x;
#ifdef INTEGER
  // An integer has no bit pattern: a negative distance shifts out every bit.
  __CPROVER_assert((c << (__CPROVER_integer)-3) == 0, "shl by the integer -3");
  __CPROVER_assert((x >> (__CPROVER_integer)-3) == 0, "lshr by the integer -3");
  __CPROVER_assert(
    (c >> (__CPROVER_integer)-3) == (c < 0 ? -1 : 0), "ashr by the integer -3");
#else
  // n is -3; two separate assumptions keep symex from propagating it as a
  // constant
  int n;
  __CPROVER_assume(n >= -3);
  __CPROVER_assume(n <= -3);
  // -3 is read as its bit pattern, 2^32 - 3, which is at least the width
  __CPROVER_assert((c << -3) == (c << n), "shl: constant and symbolic agree");
  __CPROVER_assert((c << -3) == 0, "shl by -3");
  __CPROVER_assert((x >> -3) == (x >> n), "lshr: constant and symbolic agree");
  __CPROVER_assert((x >> -3) == 0, "lshr by -3");
  __CPROVER_assert((c >> -3) == (c >> n), "ashr: constant and symbolic agree");
  __CPROVER_assert((c >> -3) == (c < 0 ? -1 : 0), "ashr by -3");
#endif
  return 0;
}
