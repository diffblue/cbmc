// N5008 [temp.spec.partial.match] + [temp.variadic]: a recursive class template
// over a NON-type parameter pack, selected via its `<H, T...>` partial
// specialization, folds at every arity.
//
//   template<int...> struct sum_t;
//   template<> struct sum_t<> { static constexpr int v = 0; };
//   template<int H, int... T> struct sum_t<H, T...>
//     { static constexpr int v = H + sum_t<T...>::v; };
//
// For EXACTLY TWO elements (`sum_t<2,3>::v`) the nested `sum_t<3>` has an
// empty deduced trailing pack `T`; the specialization pattern `<H, T...>`
// must then be checked with the empty expansion removed
// ([temp.arg.explicit]/4 note 1, [temp.variadic]/16), not by evaluating a
// non-type expansion over an empty pack, so that `sum_t<3>` uses the partial
// specialization and not the incomplete primary.  For three and four
// elements the deduced trailing pack holds non-type VALUES
// ([temp.deduct.type]/9).
//
// Non-vacuous: every arity checks a concrete sum, and the two-element
// assertion covers the empty-trailing-pack case.

extern "C" void __CPROVER_assert(int, const char *);

template <int...>
struct sum_t;
template <>
struct sum_t<>
{
  static constexpr int v = 0;
};
template <int H, int... T>
struct sum_t<H, T...>
{
  static constexpr int v = H + sum_t<T...>::v;
};

int main()
{
  __CPROVER_assert(sum_t<>::v == 0, "0 elements");
  __CPROVER_assert(sum_t<5>::v == 5, "1 element");
  __CPROVER_assert(sum_t<2, 3>::v == 5, "2 elements (regression point)");
  __CPROVER_assert(sum_t<9, 9>::v == 18, "2 elements, equal");
  __CPROVER_assert(sum_t<1, 2, 3>::v == 6, "3 elements");
  __CPROVER_assert(sum_t<1, 2, 3, 4>::v == 10, "4 elements");
  return 0;
}
