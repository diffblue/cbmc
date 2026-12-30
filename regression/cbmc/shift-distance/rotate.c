#ifndef __clang__
unsigned long long
__builtin_rotateleft64(unsigned long long, unsigned long long);
unsigned long long
__builtin_rotateright64(unsigned long long, unsigned long long);
#endif

int main()
{
  unsigned long long x;
  // 2^64 - 1 is 63 modulo 64, and 2^32 + 1 is 1
  __CPROVER_assert(
    __builtin_rotateleft64(x, 0xFFFFFFFFFFFFFFFFULL) ==
      __builtin_rotateright64(x, 1ULL),
    "rol by 2^64 - 1");
  __CPROVER_assert(
    __builtin_rotateright64(x, 0x100000001ULL) ==
      __builtin_rotateright64(x, 1ULL),
    "ror by 2^32 + 1");
  return 0;
}
