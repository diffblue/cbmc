#ifdef ROTATE
#  ifndef __clang__
unsigned int __builtin_rotateleft32(unsigned int, unsigned int);
unsigned int __builtin_rotateright32(unsigned int, unsigned int);
#  endif
#endif

int main()
{
  unsigned x;
  __CPROVER_assume(x != 0);
#ifdef ROTATE
  __CPROVER_assert(
    __builtin_rotateleft32(x, 2147483649u) == __builtin_rotateleft32(x, 1u),
    "rol by 2^31 + 1");
  __CPROVER_assert(
    __builtin_rotateright32(x, 2147483651u) == __builtin_rotateright32(x, 3u),
    "ror by 2^31 + 3");
#else
  __CPROVER_assert((x << 2147483648ULL) == 0, "shl by 2^31");
  __CPROVER_assert((x >> 2147483648ULL) == 0, "lshr by 2^31");
  int s;
  __CPROVER_assume(s < 0);
  __CPROVER_assert((s >> 2147483648ULL) == -1, "ashr by 2^31");
#endif
  return 0;
}
