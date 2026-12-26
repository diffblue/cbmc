#include <assert.h>
#include <string.h>

int main()
{
  const char s[] = "12345abc";
  // C23 7.26.5.10: the length of the initial segment that consists of
  // characters of the second string only
  assert(strspn(s, "0123456789") == 5);
  assert(strspn(s, "54321") == 5);
  assert(strspn(s, "abc") == 0);
  assert(strspn(s, "") == 0);
  assert(strspn("", "abc") == 0);
  assert(strspn(s, "0123456789abc") == 8);
  return 0;
}
