int main(void)
{
  float a, b, c;
  // NaN compares unequal to itself
  __CPROVER_assert(
    __CPROVER_isnanf(a + b) || a + b == b + a, "commutativity of +");
  __CPROVER_assert(
    __CPROVER_isnanf(a * b) || a * b == b * a, "commutativity of *");
  // only rounding can make the results differ
  __CPROVER_assert(
    __CPROVER_isnanf((a + b) + c) || __CPROVER_isnanf(a + (b + c)) ||
      (a + b) + c == a + (b + c),
    "associativity of +");
  __CPROVER_assert(
    __CPROVER_isnanf((a * b) * c) || __CPROVER_isnanf(a * (b * c)) ||
      (a * b) * c == a * (b * c),
    "associativity of *");
  __CPROVER_assert(
    __CPROVER_isnanf(a * (b + c)) || __CPROVER_isnanf(a * b + a * c) ||
      a * (b + c) == a * b + a * c,
    "distributivity");
  return 0;
}
