int x;
int y;

// The values of these conditions depend on the addresses of x and y, which
// are not known at compile time. GCC and Clang reject them as not constant.
// CBMC used to accept all of them, although &x < &y and &x > &y cannot both
// be true.
#if defined(ADDRESS_ORDER)
_Static_assert(&x < &y, "x before y");
_Static_assert(&x > &y, "x after y");
#elif defined(ADDRESS_CONVERSION)
int main(void)
{
  _Static_assert((long)&x < 5, "a small address");
}
#elif defined(ADDRESS_CONVERSION_MEMBER)
struct S
{
  int m;
  _Static_assert((char)(long)&x == 0, "the low byte of an address");
};
#endif
