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
  auto deep = [x] { return [=] { return [x] { return x; }; }; };
  x = 9;
  __CPROVER_assert(deep()()() == 7, "three levels, capture-default");
  auto later = [x]() mutable
  {
    auto inner = [=] { return x; };
    x = 100;
    return inner() + x;
  };
  __CPROVER_assert(later() == 109, "nested copy taken at its creation");
  auto generic = [x](auto d) { return [x, d] { return x + d; }; };
  x = 11;
  __CPROVER_assert(
    generic(1)() == 10 && generic(0.5)() == 9.5, "generic outer lambda");
  int y = 2;
  auto ref = [&y] { return [&] { return y; }; };
  auto r = ref();
  y = 3;
  __CPROVER_assert(r() == 3, "nested capture by reference");
  // N5008 [expr.prim.lambda.capture]/14, Example 11 (prints 123234)
  int a = 1, b = 1, c = 1;
  int pa = 0, pb = 0, pc = 0;
  auto m1 = [a, &b, &c, &pa, &pb, &pc]() mutable
  {
    auto m2 = [a, b, &c, &pa, &pb, &pc]() mutable
    {
      pa = a;
      pb = b;
      pc = c;
      a = 4;
      b = 4;
      c = 4;
    };
    a = 3;
    b = 3;
    c = 3;
    m2();
  };
  a = 2;
  b = 2;
  c = 2;
  m1();
  __CPROVER_assert(
    pa == 1 && pb == 2 && pc == 3 && a == 2 && b == 3 && c == 4,
    "nested captures of captured entities");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
