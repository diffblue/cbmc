#include <assert.h>
#include <stdlib.h>

int nondet_int(void);
char nondet_char(void);

// a string with a small buffer inside the object, as std::string has
struct str
{
  char *p;
  unsigned long len;
  union
  {
    char local[16];
    unsigned long capacity;
  } u;
};

int main(void)
{
  struct str s;
  s.p = nondet_int() ? s.u.local : malloc(16);
  __CPROVER_assume(s.p != 0);
  for(int k = 0; k < 4; ++k)
  {
    char c = nondet_char();
    __CPROVER_assume(c == '-' || (c >= '0' && c <= '9'));
    s.p[k] = c;
  }
  s.p[4] = 0;
  long v = strtol(s.p, 0, 10);
  assert(v > -1000 && v < 10000);
  assert(v != 4242);
  return 0;
}
