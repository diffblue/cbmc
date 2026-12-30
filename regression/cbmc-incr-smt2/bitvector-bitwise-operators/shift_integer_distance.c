int main()
{
  int c;
  unsigned x;
  __CPROVER_assume(x != 0);
  // Distances of type integer (symex folds the casts): a negative one counts
  // as at least the width, and so does 2^32.
  __CPROVER_assert((c << (__CPROVER_integer)-3) == 0, "shl by the integer -3");
  __CPROVER_assert(
    (x >> (__CPROVER_integer)-4294967296) == 0, "lshr by the integer -2^32");
  __CPROVER_assert(
    (c >> (__CPROVER_integer)-1) == (c < 0 ? -1 : 0), "ashr by the integer -1");
  __CPROVER_assert(
    (x << (__CPROVER_integer)4294967296) == 0, "shl by the integer 2^32");
  __CPROVER_assert(
    (x << (__CPROVER_integer)3) == x * 8, "shl by the integer 3");
  return 0;
}
