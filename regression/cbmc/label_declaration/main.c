#include <assert.h>

int nondet_int(void);

int main(void)
{
  int n = nondet_int();
  __CPROVER_assume(n >= 1 && n <= 4);
  int count = 0;

  if(n > 2)
    goto vla;

  // C23 6.8.2: a label may precede a declaration, which is executed, including
  // its initializer, whenever control reaches the label
again:
  int x = n;
  assert(x == n);
  ++count;
  if(count < 2)
  {
    x = 0;
    goto again;
  }
  assert(x == n);

  // a jump to a label in front of a declaration of a variable length array
  // does not enter the scope of the array
vla:
  int a[n];
  a[n - 1] = n;
  assert(a[n - 1] == n);

  // C23 6.8.2: labels may appear at the end of a compound statement (Visual
  // Studio permits this only with /std:clatest)
  {
    if(n == 1)
      goto end;
    count += 10;
  end:
#ifdef _MSC_VER
    ;
#endif
  }

  assert(n == 1 ? count == 2 : n == 2 ? count == 12 : count == 10);
  // this assertion fails, demonstrating that the above are reachable
  assert(count != 12);
  return 0;
}
