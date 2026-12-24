// A static constexpr data member of a class template whose initializer
// references a class template with a non-type template parameter
// (Abs<N>::value): instantiating S<1> substitutes N = 1, so S<1>::v is 1,
// as it would be with plain const.
template <long long X>
struct Abs
{
  static const long long value = (X < 0 ? -X : X);
};

template <long long N>
struct S
{
  static constexpr long long v = Abs<N>::value;
};

int main()
{
  __CPROVER_assert(S<1>::v == 1, "constexpr static member");
}
