// A constexpr static data member of a class template whose initializer
// names a member of another class template instantiated with the
// template parameter (Abs<N>::value, which becomes Abs<1>::value), used
// in a static_assert.  The shape of libc++'s std::ratio and
// std::chrono::duration.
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

static_assert(S<1>::v == 1, "constexpr static member in static_assert");
int main()
{
}
