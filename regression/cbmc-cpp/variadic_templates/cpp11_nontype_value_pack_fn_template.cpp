// N5008 [expr.sizeof]/4 + [temp.variadic]/10: `sizeof...(P)` counts the
// elements of the pack P, independently of whether P is a type or a NON-type
// parameter pack.
//
// A non-type parameter pack's name (e.g. Vs in `template<unsigned... Vs>`)
// does not parse as a type-id, unlike a TYPE parameter pack's name
// (`template<class... Vs>`).  `sizeof...(Vs)` still counts the pack: for
// `box<1,1>::n` (with `n = sizeof...(Vs)`) it is 2, and the same holds for
// every arity.  The pack can also be formed by a pack expansion whose pattern
// is a non-type value `Trait<Us>::value...` forwarded into a function
// template (`box<sz<Us>::v...>::n` in `chk`).
// g++/clang++ accept the program and compute the shown values.

extern "C" void __CPROVER_assert(int, const char *);

template <unsigned... Vs>
struct box
{
  static constexpr unsigned n = sizeof...(Vs);
};

template <class T>
struct sz
{
  static constexpr unsigned v = sizeof(T);
};

template <class... Us>
constexpr unsigned chk(Us...)
{
  return box<sz<Us>::v...>::n;
}

int main()
{
  // Direct non-type parameter pack sizeof...: count depends on arity, so these
  // three assertions are non-vacuous (a broken sizeof... cannot satisfy all).
  __CPROVER_assert(box<1>::n == 1, "sizeof... of a 1-element non-type pack");
  __CPROVER_assert(box<1, 1>::n == 2, "sizeof... of a 2-element non-type pack");
  __CPROVER_assert(
    box<1, 2, 3>::n == 3, "sizeof... of a 3-element non-type pack");

  // A non-type value pack expansion `sz<Us>::v...` forwarded into a function
  // template, then counted with sizeof...: two `char` arguments -> 2 elements.
  __CPROVER_assert(
    chk((char)1, (char)2) == 2,
    "non-type value pack Trait<Us>::value... forwarded and counted");

  return 0;
}
