// The signed left shift of a negative value: undefined in C++11 to C++17
// (C++11 [expr.shift]/2 as amended by CWG1457, C++14 and C++17); since
// C++20 (N5008 [expr.shift]/2) the value congruent to E1 * 2^E2 modulo 2^N.
// C++98 and C++03 ([expr.shift]/2) specify the value for an unsigned E1
// only, as C89 does: the result, E1 "(interpreted as a bit pattern)"
// left-shifted, is implementation-defined or undefined.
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
