#include <assert.h>
#include <math.h>

int main(int argc, char **argv)
{
  assert(signbit(-1.0) != 0);
  assert(signbit(1.0) == 0);
  assert(signbit(-0.0f) != 0);
  assert(signbit(0.0f) == 0);
  // On x86_64, the macOS SDK's signbit reads the sign of a long double from
  // bytes 8 and 9, where the x87 80-bit format has it. CBMC stores a long
  // double as IEEE binary128 there, which has its sign in byte 15.
#if !(defined(__APPLE__) && defined(__x86_64__))
  assert(signbit(-1.0l) != 0);
#endif
  assert(signbit(1.0l) == 0);

  float f = -0x1p-129f;
  float g = 0x1p-129f;
  float target = 0x0;

  float result = f + g;

  assert(result == target);

#ifndef _MSC_VER
  assert(signbit(result) == signbit(target));
#endif

  return 0;
}
