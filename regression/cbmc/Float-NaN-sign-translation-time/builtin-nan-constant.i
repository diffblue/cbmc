// __builtin_nan and its variants of a string literal are constant
// expressions for GCC and Clang, which evaluate them during translation if
// they parse the string. This file is preprocessed (.i) so that the --os
// option of each test selects the compiler flavour on any host.

// glibc's NAN is (__builtin_nanf (""))
_Static_assert(__builtin_isnan(__builtin_nanf("")), "NAN is a NaN");
_Static_assert(__builtin_isnan(__builtin_nans("0x123")), "nans is a NaN");

enum
{
  E_NAN_sign = __builtin_signbit(__builtin_nanf("")),
  E_minus_NAN_sign = __builtin_signbit(-__builtin_nanf("")),
  E_minus_NAN_plus_one_sign = __builtin_signbit(-__builtin_nanf("") + 1.0),
  E_one_minus_NAN_sign = __builtin_signbit(1.0 - __builtin_nanf("")),
  E_nanl_isnan = __builtin_isnan(__builtin_nanl("0x123"))
};

int main(void)
{
  __CPROVER_assert(!E_NAN_sign, "enumerator NAN is positive");
  __CPROVER_assert(E_minus_NAN_sign, "enumerator -NAN is negative");
  __CPROVER_assert(
    E_minus_NAN_plus_one_sign, "enumerator -NAN + 1.0 is negative");
  __CPROVER_assert(!E_one_minus_NAN_sign, "enumerator 1.0 - NAN is positive");
  __CPROVER_assert(E_nanl_isnan, "enumerator nanl is a NaN");

  int negative;
  switch(1)
  {
  case __builtin_signbit(-__builtin_nan("0x5")):
    negative = 1;
    break;
  default:
    negative = 0;
  }
  __CPROVER_assert(negative, "case label -nan is negative");

  __CPROVER_assert(
    __builtin_constant_p(-__builtin_nanf("") + 1.0), "-NAN + 1.0 is constant");
  // GCC skips a sign, Clang parses binary numbers
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("-1")), "nan of -1 is constant");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("0b1")), "nan of 0b1 is constant");
  return 0;
}
