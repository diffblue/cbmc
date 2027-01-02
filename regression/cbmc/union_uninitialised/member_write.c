// A write to one member of a union without initializer leaves its other
// bytes as they were: reads of the same unwritten bytes through two members
// give the same value (CBMC gives each byte of an object one value).
union U
{
  unsigned long long x;
  struct
  {
    unsigned short a, b, c, d;
  } s;
};

union V
{
  unsigned int i;
  unsigned char b[4];
};

int main(void)
{
  union U u;
  u.s.c = 0;
  __CPROVER_assert((unsigned short)u.x == u.s.a, "first two bytes");

  union U w;
  union U *p = &w;
  p->s.b = 1;
  __CPROVER_assert((unsigned short)(p->x >> 48) == p->s.d, "last two bytes");

  union V v;
  v.b[2] = 0;
  __CPROVER_assert((v.i & 0xffu) == v.b[0], "first byte");

  __CPROVER_assert(u.s.a == 0, "unwritten bytes are nondeterministic");
  return 0;
}
