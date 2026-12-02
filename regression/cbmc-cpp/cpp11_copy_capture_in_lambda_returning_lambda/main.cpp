// A by-copy capture in a lambda whose return statement contains another lambda
// names the closure's copy.
int main()
{
  int x = 1;
  auto make = [x] { return [x] { return x; }; };
  x = 5;
  __CPROVER_assert(make()() == 1, "inner lambda copies the outer copy");
  auto outer = [x] { return [] { return 10; }() + x; };
  x = 7;
  __CPROVER_assert(
    outer() == 15, "outer copy with a nested captureless lambda");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
