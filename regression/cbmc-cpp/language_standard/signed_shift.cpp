// The signed left shift of a non-negative value E1 by E2, for 32-bit int:
// - C++98 leaves it unspecified, which cbmc treats as in ANSI C: shifting a 1
//   into the sign bit (1 << 31) is fine, beyond it (2 << 31) is an overflow;
// - C++11 ([expr.shift]/2) requires E1 * 2^E2 to be representable in the
//   result type: 1 << 31 overflows as well;
// - C++14 and C++17 (CWG1457) require it to be representable in the
//   corresponding unsigned type, as in C++98;
// - C++20 (P1236R1) defines the result modulo 2^32: nothing overflows.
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
  return a + b;
}
