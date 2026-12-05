#include <stdint.h>
#include <string.h>

uint8_t nondet_u8(void);
uint32_t nondet_u32(void);
float nondet_float(void);

struct FloatPair
{
  uint8_t tag;
  uint8_t pad[3];
  float f;
  uint32_t sym;
};

struct U32Pair
{
  uint8_t tag;
  uint8_t pad[3];
  uint32_t bits;
  uint32_t sym;
};

struct BytesPair
{
  uint8_t tag;
  uint8_t pad[3];
  uint8_t b[4];
  uint32_t sym;
};

union Pun
{
  struct BytesPair as_bytes;
  struct U32Pair as_u32;
  struct FloatPair as_float;
};

struct BfSmall
{
  uint8_t lo : 4;
  uint8_t hi : 4;
  uint8_t sym;
};

struct BfWide
{
  uint32_t a : 12;
  uint32_t b : 20;
  uint32_t sym;
};

union BfU
{
  uint8_t raw[8];
  struct BfSmall small;
  struct BfWide wide;
};

struct InnerA
{
  uint8_t pad[4];
  uint32_t v;
};

struct InnerB
{
  uint8_t pad[4];
  uint32_t v;
  uint32_t extra;
};

union Inner
{
  struct InnerA a;
  struct InnerB b;
};

union Outer
{
  struct InnerA flat;
  union Inner nested;
};

struct PtrA
{
  uint64_t tag;
  void *p;
};

struct PtrB
{
  uint64_t tag;
  int *q;
};

union PtrU
{
  struct PtrA a;
  struct PtrB b;
};

int main(void)
{
  uint32_t sym = nondet_u32();
  uint8_t p0 = nondet_u8();

  // 1. Float <-> uint32 type punning with symbolic sibling + nondet pad.
  union Pun pf;
  pf = (union Pun){.as_float = {7, {p0, 0, 0}, 1.5f, sym}};
  __CPROVER_assert(pf.as_u32.tag == 7, "float pun tag");
  __CPROVER_assert(pf.as_u32.bits == 0x3fc00000u, "float 1.5f bits");
  __CPROVER_assert(pf.as_u32.sym == sym, "float pun sym");

  float sf = nondet_float();
  uint32_t sf_ref = 0;
  memcpy(&sf_ref, &sf, sizeof(sf_ref));
  union Pun psf;
  psf = (union Pun){.as_float = {9, {p0, 0, 0}, sf, sym}};
  __CPROVER_assert(
    psf.as_u32.bits == sf_ref, "symbolic float bits match memcpy");

  // 2. Endianness-sensitive uint32 <-> byte array punning with symbolic sibling.
  union Pun pe;
  pe = (union Pun){.as_u32 = {3, {p0, 0, 0}, 0x11223344u, sym}};
#ifdef TEST_BE
  __CPROVER_assert(pe.as_bytes.b[0] == 0x11, "BE byte 0");
  __CPROVER_assert(pe.as_bytes.b[1] == 0x22, "BE byte 1");
  __CPROVER_assert(pe.as_bytes.b[2] == 0x33, "BE byte 2");
  __CPROVER_assert(pe.as_bytes.b[3] == 0x44, "BE byte 3");
#else
  __CPROVER_assert(pe.as_bytes.b[0] == 0x44, "LE byte 0");
  __CPROVER_assert(pe.as_bytes.b[1] == 0x33, "LE byte 1");
  __CPROVER_assert(pe.as_bytes.b[2] == 0x22, "LE byte 2");
  __CPROVER_assert(pe.as_bytes.b[3] == 0x11, "LE byte 3");
#endif

  // 3. Bitfields inside structs in unions: union read must match standalone
  // memcpy.
  struct BfSmall ref_small = {0x5, 0xa, p0};
  uint8_t ref_small_bytes[2];
  memcpy(ref_small_bytes, &ref_small, sizeof(ref_small_bytes));
  union BfU ubf1;
  ubf1 = (union BfU){.small = {0x5, 0xa, p0}};
  __CPROVER_assert(ubf1.raw[0] == ref_small_bytes[0], "bf small byte 0");
  __CPROVER_assert(ubf1.raw[1] == ref_small_bytes[1], "bf small byte 1");

  struct BfWide ref_wide = {0xabc, 0x12345, sym};
  uint8_t ref_wide_bytes[8];
  memcpy(ref_wide_bytes, &ref_wide, sizeof(ref_wide_bytes));
  union BfU ubf2;
  ubf2 = (union BfU){.wide = {0xabc, 0x12345, sym}};
  __CPROVER_assert(ubf2.raw[0] == ref_wide_bytes[0], "bf wide byte 0");
  __CPROVER_assert(ubf2.raw[1] == ref_wide_bytes[1], "bf wide byte 1");
  __CPROVER_assert(ubf2.raw[2] == ref_wide_bytes[2], "bf wide byte 2");
  __CPROVER_assert(ubf2.raw[3] == ref_wide_bytes[3], "bf wide byte 3");

  // 4. Nested union literals (non-first active member at both levels).
  union Outer uo;
  uo = (union Outer){.nested = (union Inner){.b = {{p0, 0, 0, 0}, 42u, sym}}};
  __CPROVER_assert(uo.flat.v == 42u, "nested union constant preserved");
  __CPROVER_assert(uo.nested.b.extra == sym, "nested union symbolic preserved");

  // 5. Pointer-bearing union literal (void* <-> int* same-width cast).
  int target = 99;
  union PtrU up;
  up = (union PtrU){.b = {77u, &target}};
  __CPROVER_assert(up.a.tag == 77u, "ptr union tag");
  __CPROVER_assert(*(int *)up.a.p == 99, "ptr union deref");

  return 0;
}
