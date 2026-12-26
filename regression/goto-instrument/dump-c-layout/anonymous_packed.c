#ifndef _MSC_VER
// Visual Studio does not support __attribute__
struct Q
{
  char c;
  struct __attribute__((packed))
  {
    char d;
    int i;
  } p;
  char e;
};

struct Q q;
#endif

int main()
{
#ifndef _MSC_VER
  // pointer differences (unlike sizeof) are not constant expressions, so that
  // the layout of the output of dump-c is checked when that output is compiled
  // again
  __CPROVER_assert((char *)&q.p.i - (char *)&q == 2, "p.i");
  __CPROVER_assert((char *)&q.e - (char *)&q == 6, "e");
#endif
  return 0;
}
