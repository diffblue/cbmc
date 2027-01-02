#include <assert.h>

#if defined(__GLIBC__) &&                                                      \
  (__GLIBC__ > 2 || (__GLIBC__ == 2 && __GLIBC_MINOR__ >= 25))
#  include <sys/random.h>

int main()
{
  unsigned char buffer[8] = {0};
  // only the bytes in the middle are written
  ssize_t result = getrandom(buffer + 2, 4, 0);
  assert(result <= 4);
  assert(buffer[0] == 0 && buffer[1] == 0);
  assert(buffer[6] == 0 && buffer[7] == 0);

  // up to the end of the object
  getrandom(buffer + 2, 6, 0);
  assert(buffer[0] == 0 && buffer[1] == 0);

  // Linux accepts any pointer when no bytes are requested
  assert(getrandom(0, 0, 0) == 0);
  return 0;
}
#else
int main()
{
}
#endif
