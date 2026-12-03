// typeid of a glvalue of polymorphic class type is its dynamic type.
#include <cstring>
#include <typeinfo>
struct B
{
  virtual ~B()
  {
  }
};
struct D : B
{
};
struct C
{
  virtual void g()
  {
  }
};
struct M : C, D
{
};
struct V
{
};
struct W : virtual V
{
};
struct X : W
{
};
int calls = 0;
B *f(B *p)
{
  ++calls;
  return p;
}
const char *name_in_constructor = nullptr;
struct Base
{
  Base()
  {
    name_in_constructor = typeid(*this).name();
  }
  virtual ~Base()
  {
  }
};
struct Derived : Base
{
};
int main()
{
  B *p = new D;
  __CPROVER_assert(typeid(*p) == typeid(D), "dynamic type");
  __CPROVER_assert(typeid(*p) != typeid(B), "not the static type");
  __CPROVER_assert(typeid(int) != typeid(char), "distinct types");
  __CPROVER_assert(typeid(int) == typeid(const int), "top-level cv ignored");
  M m;
  D &r = m;
  C *c = &m;
  __CPROVER_assert(
    typeid(r) == typeid(M) && typeid(*c) == typeid(M), "both base subobjects");
  X x;
  W &w = x;
  __CPROVER_assert(typeid(w) == typeid(W), "not polymorphic: static type");
  __CPROVER_assert(typeid(*f(p)) == typeid(D) && calls == 1, "evaluated once");
  __CPROVER_assert(
    std::strcmp(typeid(r).name(), typeid(M).name()) == 0, "name()");
  __CPROVER_assert(
    typeid(*p).before(typeid(B)) != typeid(B).before(typeid(*p)), "before()");
  Derived d;
  __CPROVER_assert(
    std::strcmp(name_in_constructor, typeid(Base).name()) == 0,
    "in a constructor: its class");
  B *null = nullptr;
  bool caught = false;
  try
  {
    (void)typeid(*null);
  }
  catch(const std::bad_typeid &)
  {
    caught = true;
  }
  __CPROVER_assert(caught, "null pointer: bad_typeid");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
