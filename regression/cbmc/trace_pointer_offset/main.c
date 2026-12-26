#include <assert.h>

struct S
{
  int a;
  int b[4];
} s;

int A[4];
int B[4][4];

int main(void)
{
  // byte offset 24 into B, which is offset 8 into B[1]
  int(*p)[2] = (int(*)[2])B + 3;
  // byte offset 12 into s, which is offset 8 into s.b
  int(*q)[2] = (int(*)[2])(s.b + 2);
  // byte offset 38 into B, which is offset 6 into B[2]
  short *r = (short *)&B[2][1] + 1;
  // byte offset 6 into A, which is offset 2 into A[1]
  char *c = (char *)A + 6;
  assert((char *)p - (char *)B == 24);
  assert((char *)q - (char *)&s == 12);
  assert((char *)r - (char *)B == 38);
  assert(c - (char *)A == 6);
  // fails, so that the trace shows the values of p, q, r and c
  assert(p == 0 || q == 0 || r == 0 || c == 0);
  return 0;
}
