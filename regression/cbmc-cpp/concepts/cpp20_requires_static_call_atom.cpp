// N5008 [temp.constr.decl]/1 + [temp.constr.atomic]: the constrained
// converting constructor's requires-clause calls a constexpr static
// member function template, `ok<U2>()`, whose body references the
// ENCLOSING CLASS's template parameter.  With U2 deduced as int for the
// argument 0, ok<int>() is false (__is_constructible(nodet*, int); an
// int prvalue is not a null pointer constant, [conv.ptr]/1), so the
// candidate must be removed and pr(const T2&) selected -- for which the
// literal 0 IS a null pointer constant.
//
// The atom is a CALL: ok<U2>() is evaluated as a constant expression
// ([temp.constr.atomic]/3, [expr.const]) with both the member template's
// argument U2 = int and the class's argument T2 = nodet * substituted,
// and its bool result decides the constraint.  The inline-atom variant
// is cpp20_requires_class_param_atom.
//
// g++ and clang++ compile and run this cleanly.
extern "C" void __CPROVER_assert(bool, const char *);

struct nodet
{
  int v;
};

template <class T2>
struct pr
{
  T2 second;
  template <class U2>
  static constexpr bool ok()
  {
    return __is_constructible(T2, U2);
  }
  pr(const T2 &b) : second(b)
  {
  }
  template <class U2 = T2>
    requires(ok<U2>())
  pr(U2 &&b) : second(static_cast<U2 &&>(b))
  {
  }
};

int main()
{
  pr<nodet *> b(0);
  __CPROVER_assert(b.second == nullptr, "null pointer constant selected");
  return 0;
}
