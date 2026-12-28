int f();

int main()
{
  int r = f(1);
  __CPROVER_assert(r == 0, "r == 0");
  return 0;
}
