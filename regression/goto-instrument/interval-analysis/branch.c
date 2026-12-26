int main()
{
  int x;
  if(x >= 5)
    __CPROVER_assert(x >= 5, "x is at least 5");
  return 0;
}
