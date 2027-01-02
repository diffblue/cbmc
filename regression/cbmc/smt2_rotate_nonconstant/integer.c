#ifndef __clang__
// Without a prototype for the distance, it keeps the type __CPROVER_integer
// rather than being converted to the operand's type.
unsigned char __builtin_rotateleft8(unsigned char, ...);
unsigned int __builtin_rotateleft32(unsigned int, ...);
unsigned int __builtin_rotateright32(unsigned int, ...);
#endif

// Expected results, for distances d from 0 to the width minus 1
unsigned rol_ref(unsigned x, unsigned d)
{
  return d == 0 ? x : (x << d) | (x >> (32 - d));
}

unsigned ror_ref(unsigned x, unsigned d)
{
  return d == 0 ? x : (x >> d) | (x << (32 - d));
}

unsigned char rol_ref8(unsigned char x, unsigned d)
{
  return d == 0 ? x : (unsigned char)((x << d) | (x >> (8 - d)));
}

// 2^65, which no C integer type can represent
#define TWO_TO_THE_65 ((__CPROVER_integer)4294967296 * 4294967296 * 2)

int main()
{
#ifdef EVERY
  // properties of rotates by every integer n
  unsigned x, y, one = 1;
  __CPROVER_integer n;
  __CPROVER_assert(
    __builtin_rotateleft32(x, n) == __builtin_rotateleft32(x, n + 32),
    "rol by n is rol by n + 32");
  __CPROVER_assert(
    __builtin_rotateright32(y, n) == __builtin_rotateright32(y, n - 32),
    "ror by n is ror by n - 32");
  __CPROVER_assert(
    (__builtin_rotateleft32(one, n) == one) == (n / 32 * 32 == n),
    "rol of 1 by n is 1 exactly when n is a multiple of 32");
#else
  // a separate operand for each assertion keeps the solvers' problems apart
  unsigned x1, x2, x3, x4, x5;
  unsigned char c1, c2;
#  ifdef SYMBOLIC
  // The distances of the constant part as symbols; two assumptions for each
  // keep symex from propagating it as a constant.
  __CPROVER_integer n1, n2, n3, n4, n5, n6, n7;
  __CPROVER_assume(n1 >= -1);
  __CPROVER_assume(n1 <= -1);
  __CPROVER_assume(n2 >= -33);
  __CPROVER_assume(n2 <= -33);
  __CPROVER_assume(n3 >= -4294967297);
  __CPROVER_assume(n3 <= -4294967297);
  __CPROVER_assume(n4 >= TWO_TO_THE_65 + 3);
  __CPROVER_assume(n4 <= TWO_TO_THE_65 + 3);
  __CPROVER_assume(n5 >= 37);
  __CPROVER_assume(n5 <= 37);
  __CPROVER_assume(n6 >= -3);
  __CPROVER_assume(n6 <= -3);
  __CPROVER_assume(n7 >= 1099511627783);
  __CPROVER_assume(n7 <= 1099511627783);
#    define D1 n1
#    define D2 n2
#    define D3 n3
#    define D4 n4
#    define D5 n5
#    define D6 n6
#    define D7 n7
#  else
#    define D1 (-(__CPROVER_integer)1)
#    define D2 (-(__CPROVER_integer)33)
#    define D3 (-(__CPROVER_integer)4294967297)
#    define D4 (TWO_TO_THE_65 + 3)
#    define D5 ((__CPROVER_integer)37)
#    define D6 (-(__CPROVER_integer)3)
#    define D7 ((__CPROVER_integer)1099511627783)
#  endif

  // An integer distance gives its remainder from 0 to the width minus 1.
  __CPROVER_assert(
    __builtin_rotateleft32(x1, D1) == ror_ref(x1, 1), "rol by the integer -1");
  __CPROVER_assert(
    __builtin_rotateright32(x2, D2) == ror_ref(x2, 31),
    "ror by the integer -33");
  __CPROVER_assert(
    __builtin_rotateleft32(x3, D3) == rol_ref(x3, 31),
    "rol by the integer -2^32 - 1");
  __CPROVER_assert(
    __builtin_rotateright32(x4, D4) == ror_ref(x4, 3),
    "ror by the integer 2^65 + 3");
  __CPROVER_assert(
    __builtin_rotateleft32(x5, D5) == rol_ref(x5, 5), "rol by the integer 37");
  __CPROVER_assert(
    __builtin_rotateleft8(c1, D6) == rol_ref8(c1, 5),
    "rol 8-bit by the integer -3");
  __CPROVER_assert(
    __builtin_rotateleft8(c2, D7) == rol_ref8(c2, 7),
    "rol 8-bit by the integer 2^40 + 7");
#endif
  return 0;
}
