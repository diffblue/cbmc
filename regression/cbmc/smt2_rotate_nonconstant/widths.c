#include <assert.h>

#ifndef __clang__
unsigned char __builtin_rotateleft8(unsigned char, unsigned char);
unsigned short __builtin_rotateleft16(unsigned short, unsigned short);
unsigned int __builtin_rotateleft32(unsigned int, unsigned int);
unsigned long long
__builtin_rotateleft64(unsigned long long, unsigned long long);
unsigned char __builtin_rotateright8(unsigned char, unsigned char);
unsigned short __builtin_rotateright16(unsigned short, unsigned short);
unsigned int __builtin_rotateright32(unsigned int, unsigned int);
unsigned long long
__builtin_rotateright64(unsigned long long, unsigned long long);
#endif

// Reference implementations that take the distance modulo the width, as
// Clang's built-ins do.
#define REFERENCE(N, T)                                                        \
  T rol_ref##N(T x, T s)                                                       \
  {                                                                            \
    unsigned d = s % N;                                                        \
    return d == 0 ? x : (T)((x << d) | (x >> (N - d)));                        \
  }                                                                            \
  T ror_ref##N(T x, T s)                                                       \
  {                                                                            \
    unsigned d = s % N;                                                        \
    return d == 0 ? x : (T)((x >> d) | (x << (N - d)));                        \
  }

REFERENCE(8, unsigned char)
REFERENCE(16, unsigned short)
REFERENCE(32, unsigned int)
REFERENCE(64, unsigned long long)

// Both the value and the distance are unconstrained, so the distance may be
// at least the width.
#define CHECK(N, T)                                                            \
  {                                                                            \
    T x, s;                                                                    \
    assert(__builtin_rotateleft##N(x, s) == rol_ref##N(x, s));                 \
    assert(__builtin_rotateright##N(x, s) == ror_ref##N(x, s));                \
  }

int main(void)
{
  CHECK(8, unsigned char)
  CHECK(16, unsigned short)
  CHECK(32, unsigned int)
  CHECK(64, unsigned long long)
  return 0;
}
