#include <assert.h>

// C23 6.7.2.2: these declare complete types with the given underlying types.
enum big : long long;
enum small : unsigned char;

struct s
{
  enum small a;
  enum big b;
};

enum big wide(enum big b)
{
  return b;
}

int main(void)
{
  assert(sizeof(enum big) == sizeof(long long));
  assert(sizeof(enum small) == 1);
  assert(sizeof(struct s) > sizeof(long long));

  // values of the underlying type, not truncated to int
  enum big b = wide((enum big)0x100000000LL);
  assert(b == 0x100000000LL);
  assert(b + 1 != 1);

  // conversion to the underlying type unsigned char
  enum small s = (enum small)300;
  assert(s == 44);
  // promoted to int
  assert(s - 45 < 0);

  struct s x = {s, b};
  assert(x.a == 44 && x.b == 0x100000000LL);

  return 0;
}

enum big : long long
{
  BIG = 0x100000000LL
};
