// [temp.deduct.type]/9-10 and [temp.variadic]/9: a class template partial
// specialization over a function type with a function parameter pack
// (the std::function<R(A...)> pattern) must deduce the pack from the
// argument's parameter list and expand it when the specialization is
// instantiated, for zero, one and more elements: sizeof...(A) is the
// arity, the contextual conversion to bool uses the explicit operator bool,
// and a member function taking the pack can be called.

template <typename>
struct fn_traits;

template <typename R, typename... A>
struct fn_traits<R(A...)>
{
  bool engaged = false;

  // sizeof...(A) read at run time in a member function; the static data
  // member form is covered by cpp11_variadic_sizeof_static_init.
  int arity() const
  {
    return sizeof...(A);
  }

  // A member function whose parameter list is the enclosing class
  // parameter pack ([temp.variadic]/9): it must be expanded to the
  // deduced arity so the member can be called.  (Returns the arity rather
  // than R so the result is observable even when R is void.)
  int call(A...) const
  {
    return sizeof...(A);
  }

  explicit operator bool() const
  {
    return engaged;
  }
};

struct S
{
  int x;
};

int main()
{
  // Deduction of the pack across arities, including the empty pack.
  fn_traits<int()> f0;
  fn_traits<int(int)> f1;
  fn_traits<int(int, char)> f2;
  fn_traits<int(int, char, double)> f3;
  fn_traits<void(const S &)> fr;

  __CPROVER_assert(f0.arity() == 0, "zero-length pack");
  __CPROVER_assert(f1.arity() == 1, "one-element pack");
  __CPROVER_assert(f2.arity() == 2, "two-element pack");
  __CPROVER_assert(f3.arity() == 3, "three-element pack");
  __CPROVER_assert(fr.arity() == 1, "reference parameter pack");

  // The specialization must be elaborated (non-empty), so its explicit
  // operator bool is available for the contextual conversion below.
  int n = 0;
  if(f2)
    n = 1;
  __CPROVER_assert(n == 0, "operator bool elaborated and engaged is false");

  // A member function taking the class parameter pack must be callable
  // with the deduced arity, including the empty pack and a reference
  // parameter element.
  __CPROVER_assert(f0.call() == 0, "call zero-length pack member");
  __CPROVER_assert(f1.call(7) == 1, "call one-element pack member");
  __CPROVER_assert(f2.call(7, 'z') == 2, "call two-element pack member");
  __CPROVER_assert(fr.call(S{}) == 1, "call reference-parameter member");

  return 0;
}
