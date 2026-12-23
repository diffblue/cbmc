#include <stddef.h>
#include <stdint.h>
#include <string.h>

int x, y;
int *b[1];
int *slot = &y;
uintptr_t tagged;
struct S
{
  long n;
  int *p;
} s;

int main(void)
{
  // b[0] points to x after the copy
  int *a[1] = {&x};
  b[0] = &y;
  memcpy(b, a, sizeof a);
  int r1 = (x = 1) + *b[0];

  // slot points to x after the store through an integer
  tagged = (uintptr_t)&slot | 1;
  *(int **)(tagged & ~(uintptr_t)1) = &x;
  int r2 = (x = 2) + *slot;

  // s.p points to x after the store at the offset of p
  s.p = &y;
  *(int **)((char *)&s + offsetof(struct S, p)) = &x;
  int r3 = (x = 3) + *s.p;

  return r1 + r2 + r3;
}
