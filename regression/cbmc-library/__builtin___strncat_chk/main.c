#include <string.h>

struct S
{
  char small[3];
  char next;
};

int main()
{
  char buf[4] = "a";
  // with _FORTIFY_SOURCE, GCC passes __builtin_object_size(buf, 1)
  __builtin___strncat_chk(buf, "bcd", 2, sizeof(buf));
  __CPROVER_assert(buf[0] == 'a' && buf[2] == 'c' && buf[3] == 0, "copied");

#ifdef OVERFLOW
  // "abc" does not fit into s.small, but into s: no pointer check fails,
  // glibc's __strncat_chk calls __chk_fail
  struct S s;
  s.small[0] = 'a';
  s.small[1] = 0;
  __builtin___strncat_chk(s.small, "bcd", 2, sizeof(s.small));
#endif

  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
