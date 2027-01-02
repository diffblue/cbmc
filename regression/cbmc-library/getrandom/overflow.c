#include <assert.h> // defines __GLIBC__ where the C library is glibc

#if defined(__GLIBC__) &&                                                      \
  (__GLIBC__ > 2 || (__GLIBC__ == 2 && __GLIBC_MINOR__ >= 25))
#  include <sys/random.h>

int main()
{
  char buffer[16];
  // one byte more than the buffer has
  getrandom(buffer, 17, 0);
  return 0;
}
#else
// there is no model of getrandom: fail as overflow.desc expects
int main()
{
  __CPROVER_assert(0, "getrandom buffer writable");
  return 0;
}
#endif
