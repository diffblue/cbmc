int x;
int f(void)
{
  x = 1;
  return 2;
}
int main(void)
{
  // the store is sequenced after the body of f
  x = f();
  __CPROVER_assert(x == 2, "x == 2");
  return 0;
}
