// C++ [temp.deduct.call]/3: when a function parameter is a forwarding
// reference and the corresponding argument is an lvalue of type A, the template
// parameter is deduced as "lvalue reference to A" (A&), so the parameter type
// collapses to A& and binds to the lvalue.  This applies element-wise to a
// forwarding-reference parameter pack (Args&&... args) too.
//
// For `f(Args&&... args)` called with an lvalue of type A, the pack element is
// deduced as A& and the parameter type `A& &&` collapses to A&; deducing
// Args = A instead would give the parameter type A&&, which does not bind to
// the lvalue.  Header-free.

template <typename... A>
int first_of(A &&...a)
{
  int arr[] = {a...};
  return arr[0];
}

// Perfect-forwarding through a variadic wrapper to a target that distinguishes
// lvalues from rvalues.
int g(int &)
{
  return 1;
} // lvalue
int g(int &&)
{
  return 2;
} // rvalue
template <typename... A>
int fwd_to_g(A &&...a)
{
  return g(static_cast<A &&>(a)...);
}

int main()
{
  int x = 7;

  // Forwarding-reference pack with an lvalue argument must forward the value.
  __CPROVER_assert(first_of(x) == 7, "fwd-ref pack forwards lvalue value");

  // Forwarding-reference pack with an rvalue argument.
  __CPROVER_assert(first_of(7) == 7, "fwd-ref pack forwards rvalue value");

  // Perfect forwarding preserves the value category: lvalue -> g(int&),
  // rvalue -> g(int&&).
  __CPROVER_assert(fwd_to_g(x) == 1, "fwd-ref pack preserves lvalue category");
  __CPROVER_assert(fwd_to_g(7) == 2, "fwd-ref pack preserves rvalue category");

  return 0;
}
