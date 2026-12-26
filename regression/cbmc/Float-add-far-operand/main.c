// 4 exponent bits (bias 7) and 5 fraction bits: f + 3 = 8 is a power of two
typedef __CPROVER_floatbv[10][5] small_float;

int main()
{
  small_float x, y;
  __CPROVER_assume(x >= (small_float)128.0 && x <= (small_float)128.0);
  __CPROVER_assume(y >= (small_float)-0.984375 && y <= (small_float)-0.984375);
  // exactly 127.015625; the neighbours are 126 and 128
  small_float z = x + y;
  __CPROVER_assert(z == (small_float)128.0, "128 + (-0.984375) rounds to 128");
}
