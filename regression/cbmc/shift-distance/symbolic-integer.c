int main()
{
  unsigned x = 1;
  __CPROVER_integer n;
  __CPROVER_assert((x << n) <= 2, "shl of 1 by an integer is at most 2");
  return 0;
}
