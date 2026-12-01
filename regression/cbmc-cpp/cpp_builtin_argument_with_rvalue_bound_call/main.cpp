struct termt
{
  int v;
  explicit termt(int x) : v(x)
  {
  }
};

int arr[2];

int value(termt &&t)
{
  return t.v;
}

int *element(termt &&t)
{
  return &arr[t.v];
}

double as_double(termt &&t)
{
  return t.v;
}

int main()
{
  // the expansion of Catch2's CHECK(value(termt{0}) == 0) with GCC
  (void)__builtin_constant_p(value(termt{0}) == 0);
  int *p = __builtin_launder(element(termt{1}));
  __CPROVER_assert(p == &arr[1], "launder");
  __CPROVER_assert(!__builtin_isnan(as_double(termt{3})), "isnan");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
