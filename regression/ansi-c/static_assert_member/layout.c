#include <stddef.h>

// A static assertion does not declare a member, and must not change the
// layout of the structure or union that contains it. Each type is compared
// with the same type without static assertions.

struct bit_fields_with
{
  unsigned a : 7;
  _Static_assert(1, "");
  unsigned b : 7;
  _Static_assert(1, "");
  unsigned c : 7;
  _Static_assert(1, "");
  unsigned d : 7;
  _Static_assert(1, "");
  unsigned e : 4;
  _Static_assert(1, "");
  char f;
};

struct bit_fields_without
{
  unsigned a : 7;
  unsigned b : 7;
  unsigned c : 7;
  unsigned d : 7;
  unsigned e : 4;
  char f;
};

_Static_assert(
  sizeof(struct bit_fields_with) == sizeof(struct bit_fields_without),
  "bit-fields: size");
_Static_assert(
  offsetof(struct bit_fields_with, f) == offsetof(struct bit_fields_without, f),
  "bit-fields: offset of f");

struct members_with
{
  char a;
  _Static_assert(1, "");
  int b;
  _Static_assert(1, "");
  char c;
  _Static_assert(1, "");
  double d;
  _Static_assert(1, "");
  char e;
  _Static_assert(1, "");
};

struct members_without
{
  char a;
  int b;
  char c;
  double d;
  char e;
};

_Static_assert(
  sizeof(struct members_with) == sizeof(struct members_without),
  "members: size");
_Static_assert(
  offsetof(struct members_with, b) == offsetof(struct members_without, b),
  "members: offset of b");
_Static_assert(
  offsetof(struct members_with, c) == offsetof(struct members_without, c),
  "members: offset of c");
_Static_assert(
  offsetof(struct members_with, d) == offsetof(struct members_without, d),
  "members: offset of d");
_Static_assert(
  offsetof(struct members_with, e) == offsetof(struct members_without, e),
  "members: offset of e");

struct __attribute__((packed)) packed_with
{
  char a;
  _Static_assert(1, "");
  int b;
  _Static_assert(1, "");
  unsigned c : 3;
  _Static_assert(1, "");
  unsigned d : 3;
  _Static_assert(1, "");
  char e;
};

struct __attribute__((packed)) packed_without
{
  char a;
  int b;
  unsigned c : 3;
  unsigned d : 3;
  char e;
};

_Static_assert(
  sizeof(struct packed_with) == sizeof(struct packed_without),
  "packed: size");
_Static_assert(
  offsetof(struct packed_with, b) == offsetof(struct packed_without, b),
  "packed: offset of b");
_Static_assert(
  offsetof(struct packed_with, e) == offsetof(struct packed_without, e),
  "packed: offset of e");

union union_with
{
  char a;
  _Static_assert(1, "");
  int b;
  _Static_assert(1, "");
  unsigned c : 3;
  _Static_assert(1, "");
};

union union_without
{
  char a;
  int b;
  unsigned c : 3;
};

_Static_assert(
  sizeof(union union_with) == sizeof(union union_without),
  "union: size");

// C11 6.7.2.1 requires a flexible array member to be the last member; a
// static assertion after it is not a member.
struct flexible_with
{
  int n;
  char c;
  int a[];
  _Static_assert(1, "");
};

struct flexible_without
{
  int n;
  char c;
  int a[];
};

_Static_assert(
  sizeof(struct flexible_with) == sizeof(struct flexible_without),
  "flexible array member: size");
_Static_assert(
  offsetof(struct flexible_with, a) == offsetof(struct flexible_without, a),
  "flexible array member: offset");

int main(void)
{
  return 0;
}
