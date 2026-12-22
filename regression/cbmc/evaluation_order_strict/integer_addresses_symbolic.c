#include <stdint.h>
int x;
int *px = &x;
unsigned long nondet_ulong(void);
int main(void)
{
  // a pointer converted to an integer in a way the value set loses
  uintptr_t a = (uintptr_t)&x * 1;
  int *p = (int *)a;
  int r = (*p = 1) + x;
  // a symbolic integer address
  int *q = (int *)nondet_ulong();
  int *s = (int *)0x1000;
  int t = (*q = 1) + (*s = 2);
  return r + t;
}
