// N5008 [expr.type]/1: an expression of type `reference to T' has type T,
// before deduction ([temp.deduct.call]/1): `static_cast<const E *&&>(p)' is
// an xvalue of type `const E *', from which `const V<T...> &' deduces
// nothing ([temp.deduct.type]/8), so the template is not viable.
template <class... T>
struct V
{
  template <class U>
  V(U)
  {
  }
};

template <class... T>
int g(const V<T...> &)
{
  return 1;
}

int g(...)
{
  return 2;
}

struct E
{
};

int main()
{
  const E *p = nullptr;
  __CPROVER_assert(g(p) == 2, "an lvalue");
  __CPROVER_assert(g(static_cast<const E *&&>(p)) == 2, "an xvalue");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
