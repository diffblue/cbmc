// N5008 [temp.variadic]/5-6: a pack expansion `P...` produces one element per
// element of the pack `P`, whether `P` is a type or a NON-type parameter pack.
//
// Forwarding a non-type parameter pack `T...` into another template-argument
// list (`cnt<T...>`) must preserve its arity for two or more elements; binding
// a non-type pack to its first argument only would collapse it to a single
// element.
//
// Non-vacuous: with such a collapse each `n` would be 1, so every assertion
// below would fail.

extern "C" void __CPROVER_assert(int, const char *);

template <int... V>
struct cnt
{
  static constexpr int n = sizeof...(V);
};

template <int... T>
struct fwd
{
  static constexpr int n = cnt<T...>::n;
};

int main()
{
  __CPROVER_assert(fwd<>::n == 0, "0 elements");
  __CPROVER_assert(fwd<5>::n == 1, "1 element");
  __CPROVER_assert(fwd<2, 3>::n == 2, "2 elements");
  __CPROVER_assert(fwd<1, 2, 3, 4>::n == 4, "4 elements");
  return 0;
}
