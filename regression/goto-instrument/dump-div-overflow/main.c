int main()
{
  int x, y;
  __CPROVER_assume(y > 0);
  return x / y;
}
