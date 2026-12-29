// The C++ front-end, as the C front-end, evaluates __builtin_nan and its
// variants of a string literal during translation, as g++ and clang++ do
// (libstdc++'s std::numeric_limits<double>::quiet_NaN() returns
// __builtin_nan("")).

enum
{
  E_NAN_is_nan = __builtin_isnan(__builtin_nanf("")),
  E_minus_NAN_sign = __builtin_signbit(-__builtin_nanf(""))
};

union double_bits
{
  double d;
  unsigned long long u;
};

int main()
{
  __CPROVER_assert(E_NAN_is_nan, "enumerator NAN is a NaN");
  __CPROVER_assert(E_minus_NAN_sign, "enumerator -NAN is negative");

  double_bits d;
  d.d = __builtin_nan("0x123");
  __CPROVER_assert(d.u == 0x7ff8000000000123ULL, "nan of 0x123");
  d.d = __builtin_nans("");
  __CPROVER_assert(d.u == 0x7ff4000000000000ULL, "nans of empty string");
  return 0;
}
