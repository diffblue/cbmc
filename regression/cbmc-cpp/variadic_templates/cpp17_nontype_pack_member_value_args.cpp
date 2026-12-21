// N5008 [temp.arg.nontype] + [temp.variadic]/5-6: the arguments matched by a
// NON-TYPE parameter pack (e.g. `template <bool...>`) are non-type template
// arguments -- converted constant expressions -- NOT types.
//
// A dependent qualified-id such as `is_small<T>::value` can syntactically be
// a type-id or an expression.  Every argument consumed by the non-type pack,
// not only the first, is a non-type template argument and is therefore an
// expression naming the static data member `value`, not a type.
//
// Minimal trigger (no class template, no alias, no member function -- just a
// variadic non-type-parameter-pack template-id with two `Trait<T>::value`
// arguments):
//
//   template <bool... Bs> struct all_of
//   { static constexpr bool value = (Bs && ...); };
//   template <class T> struct is_small { static constexpr bool value = ...; };
//   all_of<is_small<char>::value, is_small<int>::value>::value;
//
// A single argument (`all_of<is_small<char>::value>`) and a fixed-arity
// template (`template <bool,bool> struct all_of`) do not exercise this; the
// variadic non-type pack with >=2 such arguments does.  This is the shape of
// libstdc++'s `__and_<is_X<...>...>` constraint packs.  g++ and clang++
// accept the program.

extern "C" void __CPROVER_assert(int, const char *);

template <bool... Bs>
struct all_of
{
  static constexpr bool value = (Bs && ...);
};

template <class T>
struct is_small
{
  static constexpr bool value = (sizeof(T) <= 2);
};

int main()
{
  // all_of<true, true> == true.  Exercises the 2nd pack argument
  // `is_small<short>::value`.
  __CPROVER_assert(
    (all_of<is_small<char>::value, is_small<short>::value>::value),
    "non-type parameter pack: two true Trait<T>::value arguments fold to true");

  // all_of<true, false> == false: the SECOND argument `is_small<int>::value`
  // must be correctly evaluated to `false` (sizeof(int) > 2), not dropped or
  // mis-elaborated.  Non-vacuity: distinguishes a correct evaluation of the
  // 2nd pack element from any stale/empty second-argument handling.
  __CPROVER_assert(
    (!all_of<is_small<char>::value, is_small<int>::value>::value),
    "non-type parameter pack: false 2nd argument makes all_of false");

  // Three arguments, to exercise the loop beyond the first extra element.
  __CPROVER_assert(
    (all_of<
      is_small<char>::value,
      is_small<short>::value,
      is_small<bool>::value>::value),
    "non-type parameter pack: three true arguments fold to true");

  return 0;
}
