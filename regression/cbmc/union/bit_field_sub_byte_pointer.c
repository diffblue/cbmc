// Write values that do not fill their last byte through pointers, at a byte
// offset that is not constant. Neither the simplifier nor symbolic execution
// can resolve the offset, so the SAT back-end converts byte updates and byte
// extracts with a variable offset, and the SMT2 back-ends lower them. The value
// takes the bits at the lowest addresses of the bytes it is written to: the
// least significant bits of a byte on little-endian targets, and the most
// significant ones on big-endian targets, just like the bit-fields of the
// union (and as GCC and Clang lay out bit-fields).

struct pad8_one
{
  unsigned pad : 8;
  unsigned one : 1;
};

struct pad8_nine
{
  unsigned pad : 8;
  unsigned nine : 9;
};

union U
{
  unsigned one : 1;
  unsigned nine : 9;
  struct pad8_one at1_one;
  struct pad8_nine at1_nine;
  unsigned char c[4];
  unsigned int i;
};

int main(void)
{
  union U u;
  unsigned o;
  __CPROVER_assume(o < 2);

  u.i = 0xffffffffu;
  unsigned __CPROVER_bitvector[1] *p1 =
    (unsigned __CPROVER_bitvector[1] *)(u.c + o);
  *p1 = 0;
  __CPROVER_assert(*p1 == 0, "one bit: read back");
  __CPROVER_assert(
    o == 0 ? u.one == 0 : u.at1_one.one == 0, "one bit: bit-field");
#ifdef BIG_ENDIAN_TARGET
  __CPROVER_assert(
    u.i == (o == 0 ? 0x7fffffffu : 0xff7fffffu), "one bit: big-endian");
#else
  __CPROVER_assert(
    u.i == (o == 0 ? 0xfffffffeu : 0xfffffeffu), "one bit: little-endian");
#endif

  u.i = 0xffffffffu;
  unsigned __CPROVER_bitvector[9] *p9 =
    (unsigned __CPROVER_bitvector[9] *)(u.c + o);
  *p9 = 0x155;
  __CPROVER_assert(*p9 == 0x155, "nine bits: read back");
  __CPROVER_assert(
    o == 0 ? u.nine == 0x155 : u.at1_nine.nine == 0x155,
    "nine bits: bit-field");
#ifdef BIG_ENDIAN_TARGET
  __CPROVER_assert(
    u.i == (o == 0 ? 0xaaffffffu : 0xffaaffffu), "nine bits: big-endian");
#else
  __CPROVER_assert(
    u.i == (o == 0 ? 0xffffff55u : 0xffff55ffu), "nine bits: little-endian");
#endif
}
