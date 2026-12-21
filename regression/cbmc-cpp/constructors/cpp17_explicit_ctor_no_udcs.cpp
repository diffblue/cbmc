// [class.conv.ctor]: a user-defined conversion sequence may not select an
// `explicit` constructor.
//
// `Bad b(7)` is direct-initialisation from `int`.  The explicit
// constructor `Bad(M)` is viable through the converting constructor
// `M(int)`.  The implicit copy constructor `Bad(const Bad&)` is not
// viable: binding `int` to `const Bad&` would need `int -> M -> Bad`
// through the explicit `Bad(M)`, and an implicit conversion sequence
// contains at most one user-defined conversion ([over.ics.user]) and
// never an explicit constructor.  The template constructors take at least
// two arguments, so `Bad(M)` is selected unambiguously.

struct M
{
  int v;
  M(int x) : v(x)
  {
  }
};

struct Bad
{
  int v;

  // explicit, single-arg, non-template:
  explicit Bad(M m) : v(m.v)
  {
  }

  // template ctors (not viable for a single argument):
  template <typename Diagnostic, typename... Diagnostics>
  Bad(M m, Diagnostic &&, Diagnostics &&...) : v(m.v)
  {
  }

  template <typename... Diagnostics>
  Bad(M m, int, Diagnostics &&...) : v(m.v)
  {
  }
};

int main()
{
  // Direct ctor call from int — must select the explicit
  // `Bad(M)` ctor unambiguously.  The explicit ctor is not an
  // implicit conversion from `int` to `Bad`, so the implicit copy
  // ctor `Bad(const Bad&)` is not viable for `Bad(7)`; a
  //   symbol 'Bad' does not uniquely resolve
  // error would be wrong.
  Bad b(7);
  (void)b;
  return 0;
}
