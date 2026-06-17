// The difference of two identical pointers is the integer constant 0: GCC and
// Clang accept the difference of two null pointers in integer constant
// expressions (with a warning under -pedantic), and GCC accepts that of any
// two identical pointers.
_Static_assert((char *)0 - (char *)0 == 0, "null minus null");

enum
{
  NULL_MINUS_NULL = (int *)0 - (int *)0
};

#ifndef __clang__
int *p;
_Static_assert(p - p == 0, "p minus p");

enum
{
  P_MINUS_P = p - p
};
#endif

int main(void)
{
  switch(0)
  {
  case(int *)0 - (int *)0:
    return NULL_MINUS_NULL;
  }
  return 1;
}
