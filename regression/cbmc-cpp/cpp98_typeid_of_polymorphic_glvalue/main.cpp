// typeid of a glvalue of polymorphic class type is its dynamic type.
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
int main()
{
  B *p = new D;
  __CPROVER_assert(typeid(*p) == typeid(D), "dynamic type");
  __CPROVER_assert(typeid(*p) != typeid(B), "not the static type");
  __CPROVER_assert(typeid(int) != typeid(char), "distinct types");
  __CPROVER_assert(typeid(int) == typeid(const int), "top-level cv ignored");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
