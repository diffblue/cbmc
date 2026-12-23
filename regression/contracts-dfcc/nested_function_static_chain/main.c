int apply(int (*f)(int), int v)
{
  return f(v);
}

int scale(int k)
  // clang-format off
  __CPROVER_requires(k > 0 && k < 100)
  __CPROVER_ensures(__CPROVER_return_value == 2 * k)
// clang-format on
{
  // the static chain of this GCC nested function is ghost state, which the
  // empty assigns clause must not prevent from being updated
  int mul(int x)
  {
    return x * k;
  }

  return apply(mul, 2);
}

int main(void)
{
  int k;
  scale(k);
  return 0;
}
