#ifndef _MSC_VER
// Visual Studio does not support __attribute__
struct P
{
  char c;
  struct
  {
    char d;
    int i __attribute__((aligned(8)));
  } a;
};

struct R
{
  char c;
  struct __attribute__((aligned(16)))
  {
    char d;
  } r;
};

struct P p;
struct R r;
#endif

int main()
{
#ifndef _MSC_VER
  // pointer differences (unlike sizeof) are not constant expressions, so that
  // the layout of the output of dump-c is checked when that output is compiled
  // again
  __CPROVER_assert((char *)&p.a.i - (char *)&p == 16, "a.i");
  __CPROVER_assert((char *)&r.r - (char *)&r == 16, "r");
#endif
  return 0;
}
