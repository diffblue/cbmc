#include <assert.h>

#ifndef __clang__
unsigned int __builtin_rotateleft32(unsigned int, unsigned int);
unsigned int __builtin_rotateright32(unsigned int, unsigned int);
#endif

int main(void)
{
  unsigned x, s[12];

  // 12 nested rotates in one expression, alternately left and right
  unsigned r = __builtin_rotateright32(
    __builtin_rotateleft32(
      __builtin_rotateright32(
        __builtin_rotateleft32(
          __builtin_rotateright32(
            __builtin_rotateleft32(
              __builtin_rotateright32(
                __builtin_rotateleft32(
                  __builtin_rotateright32(
                    __builtin_rotateleft32(
                      __builtin_rotateright32(
                        __builtin_rotateleft32(x, s[0]), s[1]),
                      s[2]),
                    s[3]),
                  s[4]),
                s[5]),
              s[6]),
            s[7]),
          s[8]),
        s[9]),
      s[10]),
    s[11]);

  assert(r != x);

  return 0;
}
