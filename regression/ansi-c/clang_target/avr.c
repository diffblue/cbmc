// goto-cc with clang's -target avr selects the avr architecture, whose
// layout agrees with clang's
_Static_assert(sizeof(int) == 2, "16-bit int");
_Static_assert(sizeof(void *) == 2, "16-bit pointers");
_Static_assert(sizeof(double) == 4, "32-bit double");
_Static_assert(sizeof(int) == __SIZEOF_INT__, "int as in clang");
_Static_assert(sizeof(void *) == __SIZEOF_POINTER__, "pointers as in clang");
_Static_assert(
  sizeof(long double) == __SIZEOF_LONG_DOUBLE__,
  "long double as in clang");
_Static_assert((char)-1 < 0, "signed char");

int main()
{
}
