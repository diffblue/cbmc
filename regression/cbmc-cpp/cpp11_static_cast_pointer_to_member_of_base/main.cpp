// [expr.static.cast]/12: converting a pointer to member of a derived class
// to one of a base class undoes the base class subobject's offset
struct A
{
  int a = 1;
};
struct B
{
  int b = 2;
};
struct C : A, B
{
  int c = 3;
  int f()
  {
    return c;
  }
};

extern "C" void __CPROVER_assert(bool, const char *);

int main()
{
  C obj;
  B &base = obj;
  int C::*pc = &C::b;
  int B::*pb = static_cast<int B::*>(pc);
  __CPROVER_assert(base.*pb == 2, "member of the base");
  int B::*pd = static_cast<int B::*>(&C::c);
  __CPROVER_assert(base.*pd == 3, "member of the derived class");
  int B::*null = static_cast<int B::*>(static_cast<int C::*>(nullptr));
  __CPROVER_assert(null == nullptr, "null");

  // A is at offset 0 in C
  int (A::*pf)() = static_cast<int (A::*)()>(&C::f);
  A &primary = obj;
  __CPROVER_assert((primary.*pf)() == 3, "member function");

  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
