#include <string.h>

struct S
{
  char small[3];
  char next;
};

int main()
{
  char buf[4];
  // with _FORTIFY_SOURCE, GCC passes __builtin_object_size(buf, 1)
  __builtin___strcpy_chk(buf, "abc", sizeof(buf));
  __CPROVER_assert(buf[0] == 'a' && buf[2] == 'c' && buf[3] == 0, "copied");

#ifdef OVERFLOW
  // "abc" does not fit into s.small, but into s: no pointer check fails,
  // glibc's __strcpy_chk calls __chk_fail
  struct S s;
  __builtin___strcpy_chk(s.small, "abc", sizeof(s.small));
#endif

  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
