int f(void);

int main()
{
  int x = f();
  __CPROVER_assert(x < 2, "x < 2");
  return 0;
}
