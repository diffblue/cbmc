#include <assert.h>
#include <math.h>

int __issignalingf(float);

int main()
{
  float f1, f2;
  __CPROVER_assume(!isnan(f1) || !isnan(f2));
  float r = fminf(f1, f2);
  // glibc ignores a quiet NaN argument, and returns a NaN for a signalling
  // one (see nan.c in ../fmax for the NaN results)
  assert(!isnan(f1) || __issignalingf(f1) || r == f2);
  assert(!isnan(f2) || __issignalingf(f2) || r == f1);
  assert(!(__issignalingf(f1) || __issignalingf(f2)) || isnan(r));
  assert(isnan(f1) || isnan(f2) || (f1 < f2 ? r == f1 : r == f2));
  return 0;
}
