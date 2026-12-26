int nondet_int();

int main()
{
  int x = nondet_int();
  __CPROVER_assume(x >= 0 && x <= 3);
  // at most 3 * 2^29, which is representable
  int a = x << 29;
  // overflows for some values of x, unless a 1 may be shifted into the sign
  // bit, which C89 permits
  int b = x << 30;

  int y = nondet_int();
  __CPROVER_assume(y >= 2 && y <= 3);
  // overflows for all values of y, unless a 1 may be shifted into the sign bit
  int c = y << 30;

  int n = nondet_int();
  __CPROVER_assume(n >= -4 && n <= -1);
  // shifting a negative value is undefined, yet not an overflow
  int d = n << 30;

  return 0;
}
