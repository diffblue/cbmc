#include <assert.h>
#include <stddef.h>

int nondet_int(void);

int calls;
int (*row(int (*m)[3]))[3]
{
  ++calls;
  return m;
}

int main(void)
{
  int n = nondet_int();
  __CPROVER_assume(n >= 1 && n <= 4);
  int a[n];
  int m[3][n];

  // C11 6.5.3.4p2: if the type of the operand is a variable length array
  // type, the operand is evaluated
  int i = 0;
  size_t s = sizeof(*(i++, &a));
  assert(s == n * sizeof(int));
  assert(i == 1);
  assert(sizeof(m[i++]) == n * sizeof(int));
  assert(i == 2);
  assert(sizeof(m[i++][0]) == sizeof(int));
  assert(i == 2);

  int(*p)[n] = &a;
  assert(sizeof(*(i++, p)) == n * sizeof(int));
  assert(i == 3);

  // otherwise, the operand is not evaluated
  int b[3][3];
  assert(sizeof(*row(b)) == 3 * sizeof(int));
  assert(calls == 0);
  assert(sizeof(i++) == sizeof(int));
  assert(i == 3);

  // the size of a variable length array type name is evaluated, too
  int j = 1;
  size_t t = sizeof(int[j++]);
  assert(t == sizeof(int));
  assert(j == 2);

  // without side effects, evaluating the operand is not observable: the
  // uninitialized q is not dereferenced
  int(*q)[n];
  assert(sizeof(*q) == n * sizeof(int));

  return 0;
}
