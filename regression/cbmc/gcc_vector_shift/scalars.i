typedef int v4si __attribute__((vector_size(16)));
typedef signed char v8c __attribute__((vector_size(8)));
typedef unsigned char v8uc __attribute__((vector_size(8)));
enum e
{
  E0,
  E1
};

int main(void)
{
  long long g = 0x1234567f0LL;
  long long n = 1;
  int i = 3;
  char ch = 5;
  struct
  {
    int x : 3;
  } s = {2};
  v4si v = {0, 1, 2, 3};
  v8c c8 = {0, 1, 2, 3, 4, 5, 6, 7};
  v8uc uc = {0, 1, 2, 3, 4, 5, 6, 7};

  // GCC and Clang accept these scalars: constants whose value is
  // representable in the element type, or only changes its sign, ...
  v8uc r1 = -1 >> uc;
  __CPROVER_assert(
    r1[0] == 255 && r1[1] == 127 && r1[4] == 15 && r1[7] == 1,
    "negative constant, unsigned elements");
  v8c r2 = 0xffffffffu >> c8;
  __CPROVER_assert(
    r2[0] == -1 && r2[1] == -1 && r2[7] == -1,
    "unsigned constant, signed elements");
  v4si r3 = E1 << v;
  __CPROVER_assert(r3[0] == 1 && r3[3] == 8, "enumeration constant");
  // ... other scalars whose type fits, disregarding conversions to wider
  // types, ...
  v4si r4 = (long long)i << v;
  __CPROVER_assert(r4[0] == 3 && r4[3] == 24, "widened int");
  v8uc r5 = ch << uc;
  __CPROVER_assert(
    r5[0] == 5 && r5[5] == 160 && r5[6] == 64 && r5[7] == 128, "char");
  v8uc r6 = s.x << uc;
  __CPROVER_assert(r6[0] == 2 && r6[6] == 128 && r6[7] == 0, "bit-field");
  // ... a bitwise and with a mask that fits, ...
  v4si r7 = (g & 0xff) << v;
  __CPROVER_assert(r7[0] == 0xf0 && r7[3] == 0x780, "masked long long");
  // ... and shift counts of any integer type
  v4si r8 = v >> n;
  __CPROVER_assert(r8[0] == 0 && r8[2] == 1 && r8[3] == 1, "long long count");
  return 0;
}
