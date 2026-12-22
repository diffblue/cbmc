int all_positive(int *a)
{
  for(int k = 0; k < 3; k++)
  {
    if(a[k] <= 0)
      return 0;
  }
  return 1;
}

void foo(int *a)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_assigns(i; all_positive(a): a[0])
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      a[0] = i + 1;
    }
}

int main()
{
  int a[3];
  foo(a);
  return 0;
}
