// N5008 [temp.alias]/2 + [temp.deduct.type] + [temp.variadic]/5-6: deducing a
// parameter pack THROUGH an alias template that maps the pack onto a class
// template with a fixed leading argument:
//
//   template <class T, T... I> struct iseq {};
//   template <SIZE... I> using idxseq = iseq<SIZE, I...>;     // fixed T = SIZE
//   template <SIZE... J> int apply_impl(idxseq<J...>) { ... } // deduce J
//
// This is exactly std::index_sequence
// (`template <size_t... _Idx> using index_sequence = integer_sequence<size_t,
// _Idx...>`), the parameter type of std::apply's __apply_impl.
//
// The alias's parameters are substituted into the aliased-type pattern, so
// the enclosing function's pack is deduced from it.  Covers a NON-type pack
// and a TYPE pack, each with a deducing-function pack name DIFFERENT from the
// alias's own parameter name (so it is a genuine substitution, not an
// accidental name match).
//
// g++ compiles and runs these values; clang++ accepts.  Non-vacuous: each
// assertion is a concrete function of the deduced pack.

extern "C" void __CPROVER_assert(int, const char *);
// a portable spelling of the size type (cl does not define __SIZE_TYPE__)
typedef decltype(sizeof(0)) size_t;

int add(int a, int b)
{
  return a + b;
}

template <class T, T... I>
struct iseq
{
};

// non-type parameter pack through an alias (std::index_sequence shape)
template <size_t... I>
using idxseq = iseq<size_t, I...>;

template <size_t... J>
int sum_impl(idxseq<J...>)
{
  return add(J...);
}

// type parameter pack through an alias with a fixed leading type argument
template <class... U>
struct tseq
{
};

template <class... U>
using talias = tseq<int, U...>;

template <class... W>
int count_impl(talias<W...>)
{
  return sizeof...(W);
}

int main()
{
  __CPROVER_assert(
    sum_impl(idxseq<1, 2>{}) == 3, "non-type alias pack: 1+2==3");
  __CPROVER_assert(
    count_impl(talias<char, char, char>{}) == 3, "type alias pack: count==3");
  return 0;
}
