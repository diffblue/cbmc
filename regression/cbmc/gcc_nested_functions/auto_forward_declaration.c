// An `auto` forward declaration refers to the nested function defined later in
// the same block. This permits calls before the definition and mutual
// recursion.
int main(void)
{
  int outer_var = 20;

  auto int nested_func(int x);

  // call before the definition
  int r0 = nested_func(1);

  int nested_func(int x)
  {
    return x * outer_var;
  }

  __CPROVER_assert(r0 == 20, "call before the definition");
  __CPROVER_assert(nested_func(3) == 60, "call after the definition");

  // mutual recursion
  auto int is_even(int);

  int is_odd(int n)
  {
    return n == 0 ? 0 : is_even(n - 1);
  }

  int is_even(int n)
  {
    return n == 0 ? 1 : is_odd(n - 1);
  }

  __CPROVER_assert(is_even(4) == 1, "is_even(4)");
  __CPROVER_assert(is_odd(3) == 1, "is_odd(3)");

  // `auto` is also permitted on the definition itself
  auto int twice(int x)
  {
    return 2 * x;
  }

  __CPROVER_assert(twice(outer_var) == 40, "auto definition");

  return 0;
}
