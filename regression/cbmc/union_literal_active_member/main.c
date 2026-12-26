#include <stdint.h>

struct Scope
{
  uint8_t c;
  uint8_t v;
};

struct Open
{
  uint8_t pad[8];
  uint64_t len;
  struct Scope sc;
};

struct Close
{
  uint8_t pad[8];
  uint64_t len;
};

// Close is the first member that covers the bytes of len, but the literal
// below makes Open the active member, with a non-constant pad and sibling.
union Cases
{
  struct Close Close;
  struct Open Open;
};

uint8_t nondet_u8(void);
struct Scope nondet_scope(void);

int main(void)
{
  struct Scope s = nondet_scope();
  uint8_t p = nondet_u8();
  union Cases u;
  u = (union Cases){.Open = {{p, 0, 0, 0, 0, 0, 0, 0}, 1, s}};
  uint64_t len = u.Open.len;
  int r;
  if(len >= 1)
    r = 1;
  else
    r = 2;
  __CPROVER_assert(r == 1, "folded");
  return 0;
}
