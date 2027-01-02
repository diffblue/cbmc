int main()
{
  int x;
  __CPROVER_integer a = x;
  __CPROVER_assert(a <= 2147483647, "range");
  int y = a;
  __CPROVER_assert(y == x, "round trip");
  return 0;
}
