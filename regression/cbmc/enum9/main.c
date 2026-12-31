#include <limits.h>

enum E
{
  V1 = 1,
  V2 = 2
};

struct B
{
  unsigned b : 2;
};

unsigned __int128 nondet_uint128(void);
enum E nondet_enum_E(void);
struct B nondet_struct_B(void);

int main()
{
  unsigned __int128 int x = nondet_uint128();
  __CPROVER_assume(x < (~(unsigned __int128)0) - 4);

  enum E e = nondet_enum_E();
  __CPROVER_assume(__CPROVER_enum_is_in_range(e));
  __CPROVER_assert(x + e > x, "long long plus enum");

  struct B b = nondet_struct_B();
  __CPROVER_assert(x + b.b >= x, "long long plus bitfield");
}
