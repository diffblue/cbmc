int main()
{
  int c;
  unsigned x;
  __CPROVER_assume(x != 0);
#ifdef SYMBOLIC
  // The distances of the constant part as symbols; two assumptions for each
  // keep symex from propagating it as a constant.
  __CPROVER_integer n1, n2, n3, n4, n5, n;
  __CPROVER_assume(n1 >= -4294967296);
  __CPROVER_assume(n1 <= -4294967296);
  __CPROVER_assume(n2 >= -4294967295);
  __CPROVER_assume(n2 <= -4294967295);
  __CPROVER_assume(n3 >= -1);
  __CPROVER_assume(n3 <= -1);
  __CPROVER_assume(n4 >= 4294967296);
  __CPROVER_assume(n4 <= 4294967296);
  __CPROVER_assume(n5 >= 3);
  __CPROVER_assume(n5 <= 3);
  __CPROVER_assert((x << n1) == 0, "shl by the integer -2^32");
  __CPROVER_assert((x >> n2) == 0, "lshr by the integer -2^32 + 1");
  __CPROVER_assert((c >> n3) == (c < 0 ? -1 : 0), "ashr by the integer -1");
  __CPROVER_assert((x << n4) == 0, "shl by the integer 2^32");
  __CPROVER_assert((x << n5) == x * 8, "shl by the integer 3");
  unsigned one = 1;
  __CPROVER_assert(
    ((one << n) == 0) == (n < 0 || n >= 32),
    "1 << n is 0 exactly when n < 0 or n >= 32");
#else
  // An integer distance has no bit pattern: a negative one shifts out every
  // bit, also when its value modulo 2^32 is less than 32.
  __CPROVER_assert(
    (x << (__CPROVER_integer)-4294967296) == 0, "shl by the integer -2^32");
  __CPROVER_assert(
    (x >> (__CPROVER_integer)-4294967295) == 0,
    "lshr by the integer -2^32 + 1");
  __CPROVER_assert(
    (c >> (__CPROVER_integer)-1) == (c < 0 ? -1 : 0), "ashr by the integer -1");
  __CPROVER_assert(
    (x << (__CPROVER_integer)4294967296) == 0, "shl by the integer 2^32");
  __CPROVER_assert(
    (x << (__CPROVER_integer)3) == x * 8, "shl by the integer 3");
#endif
  return 0;
}
