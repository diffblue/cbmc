// Write and read bit-fields that do not fill a byte, or that end in a partial
// byte, without simplification, so that the byte operators are lowered, as
// the SMT2 back-ends do. The bits at the lowest address are the least
// significant bits of a byte on little-endian targets, and the most
// significant ones on big-endian targets, as in GCC's layout of bit-fields.

union U
{
  unsigned five : 5;
  unsigned thirteen : 13;
  unsigned char c[2];
  unsigned int i;
};

int main()
{
  union U u;
  u.i = 0;
  u.five = 8;
  unsigned r = u.five;
  __CPROVER_assert(r == 8, "five");
#ifdef BIG_ENDIAN_TARGET
  __CPROVER_assert(u.c[0] == 0x40, "five in the most significant bits");
#else
  __CPROVER_assert(u.c[0] == 0x08, "five in the least significant bits");
#endif

  u.i = 0xffffffff;
  u.thirteen = 0x1234;
  r = u.thirteen;
  __CPROVER_assert(r == 0x1234, "thirteen");
#ifdef BIG_ENDIAN_TARGET
  __CPROVER_assert(u.c[0] == 0x91 && u.c[1] == 0xa7, "thirteen, big-endian");
#else
  __CPROVER_assert(u.c[0] == 0x34 && u.c[1] == 0xf2, "thirteen, little-endian");
#endif
}
