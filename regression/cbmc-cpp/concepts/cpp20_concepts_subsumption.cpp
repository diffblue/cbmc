// N5008 [temp.constr.order], [temp.func.order]/6: two function templates
// with the same signature and different constraints on the same
// parameter.  SignedIntegral<T> is the conjunction Integral<T> &&
// __is_signed(T), so it subsumes Integral<T> and its overload is more
// constrained; without subsumption the call would be ambiguous.

template <class T>
concept Integral = __is_integral(T);

template <class T>
concept SignedIntegral = Integral<T> && __is_signed(T);

// Overload 1: any integral
template <class T>
  requires Integral<T>
int classify(T)
{
  return 1;
}

// Overload 2: signed integral (more constrained, subsumes Overload 1)
template <class T>
  requires SignedIntegral<T>
int classify(T)
{
  return 2;
}

int main()
{
  // int is both Integral and SignedIntegral; by subsumption, overload 2
  // is selected.
  __CPROVER_assert(classify(42) == 2, "SignedIntegral subsumes Integral");
}
