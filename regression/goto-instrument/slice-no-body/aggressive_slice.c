void f(void);

void g(void)
{
  int should_be_sliced_away;
}

void h(void)
{
  __CPROVER_assert(1, "holds");
}

int main()
{
  f();
  g();
  h();
  return 0;
}
