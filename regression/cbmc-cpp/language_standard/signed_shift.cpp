// The signed left shift of a non-negative value E1 by E2, for 32-bit int:
// - C++98 and C++03 ([expr.shift]/2) specify the value for an unsigned E1
//   only, as C89 does: the result is E1 "(interpreted as a bit pattern)"
//   left-shifted, which is implementation-defined or undefined once a 1 is
//   shifted into the sign bit (1 << 31) or beyond it (2 << 31);
// - C++11 as amended by CWG1457 (a defect report against C++11, which GCC
//   and Clang apply to C++11), C++14 and C++17 ([expr.shift]/2) require
//   E1 * 2^E2 to be representable in the corresponding unsigned type:
//   1 << 31 is fine, 2 << 31 is an overflow;
// - C++20 (P1236R1) defines the result modulo 2^32: nothing overflows.
// Whatever the standard, the result is the shifted bit pattern.
// The shifts are outside main, which the C++ front end gives mode C.

int into_sign_bit(int x)
{
  return x << 31;
}

int beyond_sign_bit(int x)
{
  return x << 31;
}

int main()
{
  int a = into_sign_bit(1);
  int b = beyond_sign_bit(2);
  __CPROVER_assert(a == -2147483647 - 1, "1 << 31 == INT_MIN");
  __CPROVER_assert(b == 0, "2 << 31 == 0");
  return a + b;
}
