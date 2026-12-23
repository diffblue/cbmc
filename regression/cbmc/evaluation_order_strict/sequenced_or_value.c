int z;
_Bool set(void)
{
  z = 1;
  return 0;
}
int main(void)
{
  z = 2;
  // || sequences its operands: z == 1 is read after set has returned
  int x = (set() || (z == 1));
  __CPROVER_assert(x, "x");
  return 0;
}
