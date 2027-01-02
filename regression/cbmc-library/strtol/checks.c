#include <stdlib.h>

// The conversion of a string that is zero-terminated must not trigger any of
// the arithmetic checks inside the models of the strto* functions: their
// wrap-around arithmetic is intentional.
int main()
{
  char s[4];
  __CPROVER_assume(s[3] == 0);
  long a = strtol(s, NULL, 10);
  long long b = strtoll(s, NULL, 0);
  unsigned long c = strtoul(s, NULL, 16);
  unsigned long long d = strtoull(s, NULL, 2);
  return (int)(a & 1) + (int)(b & 1) + (int)(c & 1) + (int)(d & 1);
}
