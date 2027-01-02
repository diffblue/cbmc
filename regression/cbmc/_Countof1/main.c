#include <assert.h>
#include <stddef.h>

int nondet_int(void);

int main(void)
{
  int n = nondet_int();
  __CPROVER_assume(n >= 1 && n <= 4);

  // C2y 6.5.4.5 (N3369): if the number of elements of the array type is
  // variable, the operand is evaluated
  int vla[n];
  assert(_Countof(vla) == n);

  int i = 0;
  size_t c1 = _Countof(int[n][i++]);
  assert(c1 == n);
  assert(i == 1);

  size_t c2 = _Countof(*(i++, &vla));
  assert(c2 == n);
  assert(i == 2);

  int m[3][5][n];
  size_t c3 = _Countof(m[0][i++]);
  assert(c3 == n);
  assert(i == 3);

  // otherwise, the operand is not evaluated, even if the element type is a
  // variable length array type
  size_t c4 = _Countof(int[5][i++]);
  assert(c4 == 5);
  assert(i == 3);

  size_t c5 = _Countof(m[i++]);
  assert(c5 == 5);
  assert(i == 3);

  // this assertion fails, demonstrating that the result is not constant
  assert(_Countof(vla) == 1);
  return 0;
}
