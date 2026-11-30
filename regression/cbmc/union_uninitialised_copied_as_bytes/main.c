#include <string.h>

// 68 bytes: an array of unsigned char of this size has more elements than
// field sensitivity represents individually (64 by default)
struct rec
{
  union
  {
    struct
    {
      int v[16];
      int len;
    } s;
    int alt;
  } u;
};

int main(void)
{
  struct rec src, dst;
  memcpy(&dst, &src, sizeof(struct rec));
  __CPROVER_assert(dst.u.s.len == src.u.s.len, "member copied");
  __CPROVER_assert(dst.u.s.v[3] == src.u.s.v[3], "element copied");
  __CPROVER_assert(dst.u.alt == src.u.s.v[0], "overlapping member copied");

  unsigned char bytes[sizeof(struct rec)];
  memcpy(bytes, &src, sizeof(struct rec));
  __CPROVER_assert(
    bytes[64] == (unsigned char)src.u.s.len, "byte of an uninitialised union");

  __CPROVER_assert(dst.u.s.len == 0, "WRONG (must FAIL)");
  return 0;
}
