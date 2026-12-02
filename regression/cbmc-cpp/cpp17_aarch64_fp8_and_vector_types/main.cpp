// GCC's AArch64 built-in types __mfp8 and __Int8x8_t, used by its
// <arm_neon.h>.
typedef __mfp8 mfloat8_t;
typedef __Int8x8_t int8x8_t;
int main()
{
  __CPROVER_assert(sizeof(mfloat8_t) == 1, "sizeof(__mfp8) == 1");
  __CPROVER_assert(sizeof(int8x8_t) == 8, "sizeof(__Int8x8_t) == 8");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
