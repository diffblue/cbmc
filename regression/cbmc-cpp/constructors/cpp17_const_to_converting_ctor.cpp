// [class.copy.ctor]/1 + [dcl.init.general]/16.6.2: copy-initialization of
// a class from `const T&` (and from a `T` prvalue) through a converting
// constructor whose parameter has type `T` (by value).
//
// The implicit conversion sequence is a user-defined conversion: the
// converting constructor `resultt(T)` is called, and its parameter is
// copy-initialized from the source by the copy constructor `T(const T&)`.
// The source being const does not matter; no conversion from
// `const struct T*` to `struct T*` (which [conv.qual] forbids) is
// involved.
//
// The pattern is common in CBMC's own source: simplify_expr_array.cpp,
// simplify_expr_boolean.cpp, simplify_expr_floatbv.cpp,
// simplify_expr_struct.cpp and substitute_symbols.cpp have helpers that
// return `const exprt&` (or `const exprt`) where the enclosing function
// returns `resultt<exprt>`, converted by its `resultt(exprt)` converting
// constructor.

struct exprt
{
  int x;
  exprt() : x(0)
  {
  }
  exprt(const exprt &) = default;
};

template <typename T = exprt>
struct resultt
{
  T expr;
  // Converting constructor: takes the parameter by value.
  // NOLINTNEXTLINE(runtime/explicit)
  resultt(T _expr) : expr(static_cast<T &&>(_expr))
  {
  }
};

const exprt &get_const_expr_ref()
{
  static exprt e;
  return e;
}

exprt get_const_expr_value()
{
  return exprt{};
}

// Function returning `resultt<exprt>` whose body returns `const exprt&`.
resultt<> from_const_ref()
{
  return get_const_expr_ref();
}

// Variant: return an `exprt` by value into the same return type.
resultt<> from_const_value()
{
  return get_const_expr_value();
}

int main()
{
  resultt<> a = from_const_ref();
  resultt<> b = from_const_value();
  (void)a;
  (void)b;
  return 0;
}
