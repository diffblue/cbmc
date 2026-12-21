// The signed left shift of a negative value: undefined before C++20
// (C++11 [expr.shift]/2 as amended by CWG1457, C++14 and C++17; cbmc checks
// C++98 as C89, which specifies the value for an unsigned E1 only); since
// C++20 (N5008 [expr.shift]/2) the value congruent to E1 * 2^E2 modulo 2^N.
// The shift is outside main, which the C++ front end gives mode C.

int negative(int x)
{
  return x << 1;
}

int main()
{
  int a = negative(-1);
  __CPROVER_assert(a == -2, "-1 << 1 is -2");
  return 0;
}
