int main()
{
  int a[10];
  int i, x, y, *p;

  a[i] = 1;     // array bounds
  x = *p;       // pointer
  x = x / y;    // division by zero
  x = x + y;    // signed overflow
  x = x << y;   // undefined shift
  __CPROVER_assert(x == 0, "property 1");

  return 0;
}
