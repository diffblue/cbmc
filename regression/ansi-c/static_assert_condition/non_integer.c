int x;

// GCC rejects a condition that does not have integer type (C11 6.7.10p3),
// and so does CBMC. Clang converts any scalar condition to bool, and so does
// CBMC in Clang mode: there CHECK fails with the message of the condition if
// the condition is false, and with the second static assertion otherwise.
#ifdef __clang__
#  define CHECK(condition, message)                                            \
    _Static_assert(condition, "Clang mode: " message);                         \
    _Static_assert(0, "Clang mode: " message " is true")
#else
#  define CHECK(condition, message) _Static_assert(condition, message)
#endif

#if defined(FLOATING)
CHECK(1.5, "a floating constant");
#elif defined(NULL_POINTER)
int main(void)
{
  CHECK((void *)0, "a null pointer");
}
#elif defined(STRING_LITERAL)
struct S
{
  int m;
  CHECK("abc", "a string literal");
};
#elif defined(ADDRESS)
int main(void)
{
  CHECK(&x, "an address");
}
#elif defined(FLOATING_CONDITIONAL)
struct S
{
  int m;
  CHECK(1 ? 0 : 1.5, "a floating conditional expression");
};
#elif defined(NULLPTR)
CHECK(nullptr, "nullptr");
#elif defined(COMPLEX)
// In Clang mode, CBMC fails an invariant when it converts a complex number
// to bool.
#  ifndef __clang__
CHECK((_Complex double)1, "a complex number");
#  else
_Static_assert(0, "Clang mode: a complex number is true");
#  endif
#endif
