int main()
{
  unsigned n;
  int a[10];
  __CPROVER_assume(n <= 10);

  // clang-format off
  _Bool five = __CPROVER_exists { unsigned j; j < n && a[j] == 5 };
  // clang-format on
  __CPROVER_assume(five);
  // The witness is below n.
  __CPROVER_assert(n > 0, "n is positive");

  // clang-format off
  _Bool six = __CPROVER_exists { unsigned j; j < n && a[j] == 6 };
  // clang-format on
  // Nothing says that some element is 6.
  __CPROVER_assert(six, "some element is 6");
  return 0;
}
