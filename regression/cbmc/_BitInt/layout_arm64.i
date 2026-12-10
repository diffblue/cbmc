// Sizes and alignments as GCC 16 and Clang 21 have them on AArch64 (AAPCS64).
// A preprocessed file, so that --arch applies on any host.
struct s1
{
  _BitInt(33) x;
  char c;
};
struct s2
{
  char c;
  unsigned _BitInt(129) x;
};

int main(void)
{
  __CPROVER_assert(
    sizeof(unsigned _BitInt(1)) == 1 && _Alignof(unsigned _BitInt(1)) == 1,
    "1");
  __CPROVER_assert(sizeof(_BitInt(9)) == 2 && _Alignof(_BitInt(9)) == 2, "9");
  __CPROVER_assert(sizeof(_BitInt(17)) == 4 && _Alignof(_BitInt(17)) == 4, "17");
  __CPROVER_assert(sizeof(_BitInt(33)) == 8 && _Alignof(_BitInt(33)) == 8, "33");
  __CPROVER_assert(
    sizeof(_BitInt(65)) == 16 && _Alignof(_BitInt(65)) == 16, "65");
  __CPROVER_assert(
    sizeof(_BitInt(129)) == 32 && _Alignof(_BitInt(129)) == 16, "129");
  __CPROVER_assert(
    sizeof(_BitInt(257)) == 48 && _Alignof(_BitInt(257)) == 16, "257");
  __CPROVER_assert(sizeof(_BitInt(65535)) == 8192, "65535");
  __CPROVER_assert(
    sizeof(struct s1) == 16 && __builtin_offsetof(struct s1, c) == 8, "s1");
  __CPROVER_assert(
    sizeof(struct s2) == 48 && _Alignof(struct s2) == 16 &&
      __builtin_offsetof(struct s2, x) == 16,
    "s2");
  return 0;
}
