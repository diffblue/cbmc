// is_ok's contract is weaker than its body: the contract allows a result of
// 0, which would make a[0] not assignable, while the body always returns 1.
int is_ok(int *a)
  // clang-format off
  __CPROVER_ensures(__CPROVER_return_value >= 0)
// clang-format on
{
  return 1;
}

void foo(int *a)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_assigns(i; is_ok(a): a[0])
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      a[0] = i;
    }
}

int main()
{
  int a[3];
  foo(a);
  return 0;
}
