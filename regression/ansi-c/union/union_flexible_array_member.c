// C11 6.7.2.1 §18 allows flexible array members in structures, but not in
// unions. GCC (since version 15, see "Unions with Flexible Array Members" in
// its manual) and Clang (since version 19) accept them in unions as an
// extension. Such a member has size zero and the alignment of its element
// type, so a union has the size of its other members, and size zero if all of
// its members are flexible array members. GCC and Clang agree on all of the
// following.

#include <stddef.h>

// an anonymous union whose only member is a flexible array member
union
{
  char flexible_array_member[];
};

// a named union
union U
{
  int n;
  char flexible_array_member[];
};

union one_fam
{
  int a;
  int b[];
};
_Static_assert(sizeof(union one_fam) == sizeof(int), "");
_Static_assert(_Alignof(union one_fam) == _Alignof(int), "");

union only_fam
{
  int b[];
};
_Static_assert(sizeof(union only_fam) == 0, "");
_Static_assert(_Alignof(union only_fam) == _Alignof(int), "");

union only_fams
{
  int i[];
  char c[];
  short s[];
};
_Static_assert(sizeof(union only_fams) == 0, "");
_Static_assert(_Alignof(union only_fams) == _Alignof(int), "");

// the alignment of the flexible array member requires tail padding
union fam_alignment
{
  char c;
  int b[];
};
_Static_assert(sizeof(union fam_alignment) == sizeof(int), "");

union fam_padding
{
  char c[sizeof(int) + 1];
  int b[];
};
_Static_assert(sizeof(union fam_padding) == 2 * sizeof(int), "");

union __attribute__((packed)) packed_fam
{
  char c;
  int b[];
};
_Static_assert(sizeof(union packed_fam) == 1, "");
_Static_assert(_Alignof(union packed_fam) == 1, "");

// a flexible array member alone in a structure (also a GCC extension)
struct only_fam_struct
{
  int b[];
};
_Static_assert(sizeof(struct only_fam_struct) == 0, "");

union struct_fam
{
  struct only_fam_struct s;
  int x[];
};
_Static_assert(sizeof(union struct_fam) == 0, "");

// systemd's struct EntryArrayObject (sd-journal/journal-def.h)
struct __attribute__((packed)) entry_array
{
  char c;
  long long next;
  union
  {
    long long regular[];
    int compact[];
  } items;
};
_Static_assert(sizeof(struct entry_array) == 1 + sizeof(long long), "");
_Static_assert(
  offsetof(struct entry_array, items) == 1 + sizeof(long long),
  "");

// an anonymous union, as in systemd's DnsSvcParam (shared/dns-rr.h)
struct anonymous
{
  char c;
  union
  {
    int a[];
    char b[];
  };
};
_Static_assert(sizeof(struct anonymous) == sizeof(int), "");
_Static_assert(offsetof(struct anonymous, a) == _Alignof(int), "");
_Static_assert(offsetof(struct anonymous, b) == _Alignof(int), "");

// other members and a flexible array member, as in systemd's sd_json_variant
// (sd-json/sd-json.c)
struct mixed
{
  int i;
  union
  {
    void *p;
    char string[];
  };
};
_Static_assert(offsetof(struct mixed, string) == offsetof(struct mixed, p), "");
_Static_assert(
  sizeof(struct mixed) - offsetof(struct mixed, string) == sizeof(void *),
  "");

// a union with a flexible array member that is not the last member
struct not_last
{
  int n;
  union
  {
    int a[];
    char b[];
  } u;
  int after;
};
_Static_assert(sizeof(struct not_last) == 2 * sizeof(int), "");
_Static_assert(offsetof(struct not_last, after) == sizeof(int), "");

// initializers that do not initialize the flexible array member
union one_fam g1 = {1};
union one_fam g2 = {.a = 2};
union one_fam g3 = {.b = {}};

int main(void)
{
  union one_fam l = {.a = 3};
  return l.a;
}
