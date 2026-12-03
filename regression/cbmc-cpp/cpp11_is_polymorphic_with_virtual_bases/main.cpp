// A class is polymorphic if it declares or inherits a virtual function; a
// virtual base alone does not make it one.
struct V
{
};
struct W : virtual V
{
};
struct P
{
  virtual void f()
  {
  }
};
struct Q : virtual P
{
};
struct R : W
{
  virtual ~R()
  {
  }
};
int main()
{
  __CPROVER_assert(!__is_polymorphic(W), "a virtual base only");
  __CPROVER_assert(__is_polymorphic(P), "a virtual function");
  __CPROVER_assert(__is_polymorphic(Q), "inherited through a virtual base");
  __CPROVER_assert(__is_polymorphic(R), "a virtual destructor");
  __CPROVER_assert(!__is_empty(W), "a class with a virtual base is not empty");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
