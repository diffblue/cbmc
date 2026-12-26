int __CPROVER_uninterpreted_f(int);

int main()
{
  int a[3];
  // clang-format off
  __CPROVER_assume(__CPROVER_forall {
    int i;
    (0 <= i && i < 3) ==> a[i] == __CPROVER_uninterpreted_f(i)
  });
  // clang-format on
  __CPROVER_assert(a[1] == __CPROVER_uninterpreted_f(1), "a[1] is f(1)");
  return 0;
}
