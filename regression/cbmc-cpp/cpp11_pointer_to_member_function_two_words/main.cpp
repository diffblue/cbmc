#include <cstring>

// The Itanium C++ ABI (section 2.3) represents a pointer to member function
// by a pair (ptr, adj), where adj adjusts `this' to the class of the
// member, which conversions between base and derived classes change.

struct A
{
  int a = 1;
  virtual int v()
  {
    return 10;
  }
  int f()
  {
    return a;
  }
};
struct B
{
  int b = 2;
  int g()
  {
    return b;
  }
  virtual int w()
  {
    return 20;
  }
};
struct C : A, B
{
  int c = 3;
  int v() override
  {
    return 30;
  }
  int w() override
  {
    return 40 + c;
  }
  int h()
  {
    return c;
  }
};

struct H
{
  int (A::*pmf)();
  char c;
};

template <int (B::*P)()>
int call(B &b)
{
  return (b.*P)();
}

extern "C" void __CPROVER_assert(bool, const char *);

int main()
{
  C obj;
  // Itanium C++ ABI 2.3: a pair (ptr, adj)
  __CPROVER_assert(sizeof(int(A::*)()) == 2 * sizeof(void *), "size");
  __CPROVER_assert(alignof(int(A::*)()) == alignof(void *), "alignment");
  __CPROVER_assert(sizeof(H) == 3 * sizeof(void *), "struct containing one");

  int (A::*pv)() = &A::v;
  __CPROVER_assert((obj.*pv)() == 30, "virtual");
  int (A::*pf)() = &A::f;
  __CPROVER_assert((obj.*pf)() == 1, "non-virtual");

  // B is at a non-zero offset in C
  int (B::*pg)() = &B::g;
  __CPROVER_assert((obj.*pg)() == 2, "member of the second base");
  int (C::*pc)() = pg;
  __CPROVER_assert((obj.*pc)() == 2, "converted to the derived class");
  C *pobj = &obj;
  __CPROVER_assert((pobj->*pc)() == 2, "through a pointer");
  int (C::*pw)() = &B::w;
  __CPROVER_assert((obj.*pw)() == 43, "virtual, converted");
  int (B::*back)() = static_cast<int (B::*)()>(pc);
  __CPROVER_assert((obj.*back)() == 2, "converted back to the base");
  int (B::*pch)() = static_cast<int (B::*)()>(&C::h);
  __CPROVER_assert((obj.*pch)() == 3, "derived member through the base");

  int (C::*null_pmf)() = nullptr;
  __CPROVER_assert(!null_pmf, "null");
  __CPROVER_assert(null_pmf == nullptr, "null compares equal to nullptr");
  int (C::*converted_null)() = static_cast<int (B::*)()>(nullptr);
  __CPROVER_assert(!converted_null, "converted null");
  __CPROVER_assert(pg == &B::g && pv != nullptr, "comparison");
  __CPROVER_assert(pc != &C::h, "different functions");

  int (B::*copy)();
  std::memcpy(&copy, &pg, sizeof(pg));
  __CPROVER_assert((obj.*copy)() == 2, "memcpy");

  H holder = {&A::f, 'x'};
  H holder2 = holder;
  __CPROVER_assert((obj.*holder2.pmf)() == 1, "member of a struct");

  int (B::*table[2])() = {&B::g, &B::w};
  __CPROVER_assert((obj.*table[1])() == 43, "array element");

  __CPROVER_assert(call<&B::g>(obj) == 2, "template argument");

  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
