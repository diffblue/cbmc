int main()
{
  unsigned x;
  // x / 7 can be any value up to 613566756, so these must fail
  __CPROVER_assert(x / 7 != 5, "quotient five reachable");
  __CPROVER_assert(x / 7 * 7 + x % 7 == x + 1, "wrong identity");
  unsigned char c;
  __CPROVER_assert(c / 0 == 0, "division by zero");
  return 0;
}
