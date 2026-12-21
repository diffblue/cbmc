// N5008 [temp.names]/3.2: the `template` keyword before a member template-id is
// only REQUIRED when the nested-name-specifier is dependent on a template
// parameter.  For a NON-dependent qualified-id -- e.g. naming a member of the
// concrete class-template specialization `C<int>` -- it is optional; g++ and
// clang++ accept the program without it.
//
// The parser must accept a qualified-id whose nested-name-specifier is a
// class-template-id and whose next component is itself a member template-id,
// when the disambiguating `template` keyword is absent:
//
//   C<int>::al<char>::value            // keyword absent
//   C<int>::template al<char>::value   // keyword present
//
// A `name<...>::` nested-name-specifier can only be a template-id, and a
// concrete instantiation like `C<int>` is not dependent (its arguments involve
// no template parameter).  The inner member may be a member alias template
// (`using al = ...`, used here) or a nested class template, and a single inner
// argument suffices.
//
// This is the shape of libstdc++'s std::tuple constraint access
// `_TupleConstraints<_Types...>::__constructible<_UTypes...>`; libstdc++ writes
// it WITH the `template` keyword (the nested-name-specifier there is dependent),
// so std::tuple itself does not depend on this, but the form without the
// keyword is well-formed C++.
//
// Non-vacuity: assertion 2 distinguishes `al<char>` (P<char>::value == true)
// from `al<int>` (P<int>::value == false), so a correct parse must resolve the
// inner template argument, not merely accept the syntax.

extern "C" void __CPROVER_assert(int, const char *);

template <class>
struct P
{
  static constexpr bool value = false;
};
template <>
struct P<char>
{
  static constexpr bool value = true;
};

template <class T>
struct C
{
  template <class A>
  using al = P<A>;
};

int main()
{
  __CPROVER_assert(
    C<int>::al<char>::value,
    "member template-id after non-dependent class-template-id (true case)");
  __CPROVER_assert(
    !C<int>::al<int>::value,
    "member template-id after non-dependent class-template-id (false case)");
  return 0;
}
