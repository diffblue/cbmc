// N5008 [temp.spec.partial.match] + [temp.alias]/2 + [temp.deduct]: a class
// template partial specialization is selected when its argument list, after
// deduction and substitution, matches the specialization arguments and every
// substituted argument is valid.  The detection idiom relies on this:
//
//   template <template <typename...> class Op, typename Arg, typename = void>
//   struct has { static constexpr bool value = false; };
//   template <template <typename...> class Op, typename Arg>
//   struct has<Op, Arg, void_t<Op<Arg>>> { static constexpr bool value = true; };
//
// For has<foo_t, WithFoo> (where foo_t<T> = typename T::foo and WithFoo has a
// member foo), Op<Arg> = foo_t<WithFoo> = int is valid, so void_t<Op<Arg>> is
// void, the partial specialization matches, and value is TRUE.  g++ and clang++
// agree (WithFoo=1, NoFoo=0).
//
// For a template template parameter, the deduced binding Op -> foo_t must be
// substituted into the written argument void_t<Op<Arg>> before it is compared
// with the specialization arguments.  The equivalent detection written with a
// direct member access ( void_t<typename T::foo> ) involves no template
// template parameter; this is the template-template-parameter analogue (the
// shape of libstdc++ std::__detected_or).
//
// Non-vacuous: assertion 3 ("WRONG") must FAIL.

extern "C" void __CPROVER_assert(int, const char *);

template <typename...>
using void_t = void;

template <typename T>
using foo_t = typename T::foo;

template <template <typename...> class Op, typename Arg, typename = void>
struct has
{
  static constexpr bool value = false;
};

template <template <typename...> class Op, typename Arg>
struct has<Op, Arg, void_t<Op<Arg>>>
{
  static constexpr bool value = true;
};

struct WithFoo
{
  using foo = int;
};

struct NoFoo
{
};

int main()
{
  __CPROVER_assert(has<foo_t, WithFoo>::value, "Op<WithFoo> valid -> detected");
  __CPROVER_assert(
    !has<foo_t, NoFoo>::value, "Op<NoFoo> invalid -> not detected");
  __CPROVER_assert(!has<foo_t, WithFoo>::value, "WRONG must FAIL");
  return 0;
}
