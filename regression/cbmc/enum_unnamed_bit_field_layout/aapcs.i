// Layout of unnamed bit-fields of enum type, `enum E : <width>;`, with AAPCS64
// (Arm, other than on Apple platforms), where unnamed bit-fields affect the
// alignment of a structure. The layouts are those of GCC 15 and Clang 21 on
// AArch64 Linux.

enum E
{
  A,
  B,
  C
};

enum F : unsigned char
{
  X,
  Y
};

// A width of 0 ends the run of bit-fields: the next member starts at the next
// boundary of the type of the unnamed bit-field, here 4 bytes.
struct zero
{
  char a;
  enum E : 0;
  char b;
};

struct zero_bits
{
  unsigned char a : 3;
  enum E : 0;
  unsigned char b : 3;
};

struct one
{
  char a;
  enum E : 1;
  char b;
};

struct two
{
  char a;
  enum E : 2;
  char b;
};

// The type of the bit-fields is enum F, which has 1 byte.
struct zero_fixed
{
  char a;
  enum F : 0;
  char b;
};

struct two_fixed
{
  char a;
  enum F : 2;
  char b;
};

struct list
{
  enum E : 2, x : 3;
  char c;
};

struct qualified
{
  const enum E : 2;
  char c;
};

_Static_assert(sizeof(struct zero) == 8, "sizeof(struct zero)");
_Static_assert(_Alignof(struct zero) == 4, "_Alignof(struct zero)");
_Static_assert(
  __builtin_offsetof(struct zero, b) == 4,
  "offsetof(struct zero, b)");
_Static_assert(sizeof(struct zero_bits) == 8, "sizeof(struct zero_bits)");
_Static_assert(_Alignof(struct zero_bits) == 4, "_Alignof(struct zero_bits)");
_Static_assert(sizeof(struct one) == 4, "sizeof(struct one)");
_Static_assert(_Alignof(struct one) == 4, "_Alignof(struct one)");
_Static_assert(
  __builtin_offsetof(struct one, b) == 2,
  "offsetof(struct one, b)");
_Static_assert(sizeof(struct two) == 4, "sizeof(struct two)");
_Static_assert(_Alignof(struct two) == 4, "_Alignof(struct two)");
_Static_assert(
  __builtin_offsetof(struct two, b) == 2,
  "offsetof(struct two, b)");
_Static_assert(sizeof(struct zero_fixed) == 2, "sizeof(struct zero_fixed)");
_Static_assert(_Alignof(struct zero_fixed) == 1, "_Alignof(struct zero_fixed)");
_Static_assert(
  __builtin_offsetof(struct zero_fixed, b) == 1,
  "offsetof(struct zero_fixed, b)");
_Static_assert(sizeof(struct two_fixed) == 3, "sizeof(struct two_fixed)");
_Static_assert(_Alignof(struct two_fixed) == 1, "_Alignof(struct two_fixed)");
_Static_assert(
  __builtin_offsetof(struct two_fixed, b) == 2,
  "offsetof(struct two_fixed, b)");
_Static_assert(sizeof(struct list) == 4, "sizeof(struct list)");
_Static_assert(_Alignof(struct list) == 4, "_Alignof(struct list)");
_Static_assert(
  __builtin_offsetof(struct list, c) == 1,
  "offsetof(struct list, c)");
_Static_assert(sizeof(struct qualified) == 4, "sizeof(struct qualified)");
_Static_assert(_Alignof(struct qualified) == 4, "_Alignof(struct qualified)");
_Static_assert(
  __builtin_offsetof(struct qualified, c) == 1,
  "offsetof(struct qualified, c)");

struct zero_bits zero_bits;

int main(void)
{
  // b is in the unit after the one of a
  zero_bits.b = 7;
  __CPROVER_assert(((unsigned char *)&zero_bits)[4] == 7, "zero_bits.b");
  return 0;
}
