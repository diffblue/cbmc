#include <stddef.h>

// C2y 6.5.4.5 (N3369): _Countof yields the number of elements of an array
// as an integer constant expression of type size_t, unless the array is a
// variable length array.
static int a[5];
int b[3][4];
typedef double td[6];
td c;

_Static_assert(_Countof(a) == 5, "expression");
_Static_assert(_Countof(int[7]) == 7, "type name");
_Static_assert(_Countof a == 5, "no parentheses");
_Static_assert(_Countof((a)) == 5, "parenthesized expression");
#ifdef __GNUC__
// CBMC does not support _Generic in Visual Studio mode
_Static_assert(_Generic(_Countof(a), size_t: 1, default: 0), "size_t");
#endif
_Static_assert(_Countof(b) == 3, "outermost dimension");
_Static_assert(_Countof(b[0]) == 4, "inner dimension");
_Static_assert(_Countof(b)[0] == 4, "postfix expression");
_Static_assert(_Countof(td) == 6, "typedef");
_Static_assert(_Countof(c) == 6, "typedef'd object");
_Static_assert(_Countof("abc") == 4, "string literal");
_Static_assert(_Countof(int[2][3][4]) == 2, "multi-dimensional type name");

int d[_Countof(a)];
_Static_assert(sizeof(d) == sizeof(a), "array size");

enum
{
  E = _Countof(b)
};
_Static_assert(E == 3, "enumeration constant");

int main(int argc, char **argv)
{
  (void)argv;
  int vla[argc][5];
  // the outermost dimension is constant: an integer constant expression
  _Static_assert(_Countof(vla[0]) == 5, "row of a variable length array");
  switch(argc)
  {
  case _Countof(a):
    return 1;
  }
  return _Countof(vla) != (size_t)argc;
}
