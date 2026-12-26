#include <assert.h>

// The assert macros of glibc without GCC extensions, and of macOS.
void __assert_fail(const char *, const char *, unsigned, const char *);
void __assert_rtn(const char *, const char *, int, const char *);

#define ASSERT_GLIBC(e)                                                        \
  ((e) ? (void)0 : __assert_fail(#e, __FILE__, __LINE__, __func__))
#define ASSERT_MACOS(e)                                                        \
  (__builtin_expect(!(e), 0) ? __assert_rtn(__func__, __FILE__, __LINE__, #e)  \
                             : (void)0)

int f(int x)
{
  return x;
}

int main()
{
  int x;
  assert(f(x) == x);
  ASSERT_GLIBC(f(x) == x);
  ASSERT_MACOS(f(x) == x);
  return 0;
}
