// [temp.deduct]/[temp.variadic]: a variadic class template partial
// specialization whose base-class non-type argument names the SAME template
// with its own parameter pack -- the shape of libstdc++'s `__and_`:
//
//   template <class B1, class... Bn>
//   struct And<B1, Bn...> : bc<B1::value && And<Bn...>::value> {};
//
// recurses by peeling one element off the pack per level.  Here the trait is
// instantiated with two arguments inside constexpr function bodies, so the
// instantiation is nested: each recursive `And<Bn...>` step deduces its own
// pack (empty at the last step), independent of the enclosing instance's
// binding.  Two or more arguments is the common case and the shape of
// `std::tuple`'s constructor SFINAE; with a single argument the recursion
// bottoms out at the primary template.

template <bool V>
struct bc
{
  static constexpr bool value = V;
};
template <class...>
struct And : bc<true>
{
};
template <class B1, class... Bn>
struct And<B1, Bn...> : bc<B1::value && And<Bn...>::value>
{
};

template <bool C>
struct Sel
{
  static const int v = C ? 7 : 0;
};

// constexpr functions whose bodies instantiate a two-argument recursive And.
static constexpr bool all_true()
{
  return And<bc<true>, bc<true>>::value;
}
static constexpr bool has_false()
{
  return And<bc<true>, bc<false>>::value;
}

int main()
{
  __CPROVER_assert(Sel<all_true()>::v == 7, "And<true, true> folds to true");
  __CPROVER_assert(Sel<has_false()>::v == 0, "And<true, false> folds to false");
  // non-vacuity: a wrong value must FAIL.
  __CPROVER_assert(Sel<all_true()>::v == 0, "WRONG (must FAIL)");
  return 0;
}
