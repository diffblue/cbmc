int main()
{
  int a[10];
  int *p = a + 5, *q = a + 7;

  // the difference of two pointers into the same array does not overflow,
  // also when it is negative
  long long d1 = q - p;
  long long d2 = p - q;

  __CPROVER_assert(d2 == -2, "property 1"); // passes

  return 0;
}
