// GCC and Clang fold some calls of built-in functions and statement
// expressions also without optimisation, and answer 1 for them in constant
// expressions (gcc 13 and 14, clang 18 and 20).  CBMC does not fold calls in
// the front end, and answers 0.
int main()
{
  _Static_assert(
    __builtin_constant_p(__builtin_strlen("abc")), "__builtin_strlen(\"abc\")");
  _Static_assert(__builtin_constant_p(({ 3; })), "({ 3; })");
  return 0;
}
