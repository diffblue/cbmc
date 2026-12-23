// A _Bool is 0 or 1, which every floating-point type represents: its
// conversion does not round, and constant expressions may contain it
_Static_assert((double)(_Bool)1 == 1.0, "conversion of a _Bool");
_Static_assert((_Bool)1 + 1.0 == 2.0, "arithmetic with a _Bool");
enum
{
  two = (int)(2.0 * (_Bool)1)
};

int main()
{
#ifdef __GNUC__
  __CPROVER_assert(__builtin_constant_p((float)(_Bool)0), "constant");
#endif
  __CPROVER_assert(two == 2, "enumeration value");
  return 0;
}
