// A conditional expression whose operands are lvalues, one of them a call,
// designates the object of the selected operand; the other is not evaluated.
// One whose operand is converted to the other's class type is a prvalue.
int z = 0;
int calls = 0;
int &g()
{
  ++calls;
  return z;
}

struct C
{
  double r;
  C(double x) : r(x)
  {
  }
  C(const C &o) : r(o.r)
  {
  }
  ~C()
  {
  }
};

int main()
{
  int y = 0;
  int i = 1;
  (i == 1 ? y : g()) = 5;
  __CPROVER_assert(y == 5 && z == 0 && calls == 0, "assigned to y");
  (i == 0 ? y : g()) = 6;
  __CPROVER_assert(y == 5 && z == 6 && calls == 1, "assigned to z");
  int &r = i == 1 ? g() : y;
  r = 7;
  __CPROVER_assert(z == 7 && calls == 2, "reference bound to z");
  int *p = &(i == 1 ? y : g());
  __CPROVER_assert(p == &y && calls == 2, "address of y");
  ++(i == 1 ? g() : y);
  __CPROVER_assert(z == 8 && calls == 3, "incremented z");

  C b(1);
  C c = i == 0 ? b : 0;
  __CPROVER_assert(c.r == 0, "converted to a class prvalue");

  __CPROVER_assert(false, "WRONG (must FAIL)");
}
