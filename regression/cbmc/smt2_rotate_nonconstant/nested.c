#include <assert.h>

#ifndef __clang__
unsigned int __builtin_rotateleft32(unsigned int, unsigned int);
unsigned int __builtin_rotateright32(unsigned int, unsigned int);
#endif

unsigned rol_ref(unsigned x, unsigned s)
{
  s %= 32;
  return s == 0 ? x : (x << s) | (x >> (32 - s));
}

unsigned ror_ref(unsigned x, unsigned s)
{
  s %= 32;
  return s == 0 ? x : (x >> s) | (x << (32 - s));
}

_Bool nondet_bool(void);

int main(void)
{
  unsigned x;
  // each distance is one of two values, so that the solvers decide quickly
  unsigned a = nondet_bool() ? 3 : 40;
  unsigned b = nondet_bool() ? 31 : 64;
  unsigned c = nondet_bool() ? 0 : 65;
  unsigned d = nondet_bool() ? 1 : 0x80000001u;

  // nested rotates in one expression, one of them in a distance
  unsigned r = __builtin_rotateright32(
    __builtin_rotateleft32(__builtin_rotateright32(x, a), b),
    __builtin_rotateleft32(c, d));

  assert(r == ror_ref(rol_ref(ror_ref(x, a), b), rol_ref(c, d)));

  return 0;
}
