union U
{
  __CPROVER_bool b;
  unsigned char c;
};

int main(void)
{
  union U u;
  unsigned char c0;
  u.c = c0;

  // the Boolean is the first bit of the byte
#ifdef BIG_ENDIAN
  unsigned char mask = 0x80;
#else
  unsigned char mask = 1;
#endif
  __CPROVER_assert(u.b == ((c0 & mask) != 0), "u.b is a bit of u.c");

  __CPROVER_bool v;
  u.b = v;
  __CPROVER_assert(u.c == (v ? (c0 | mask) : (c0 & ~mask)), "only one bit");
  __CPROVER_assert(u.b == v, "u.b reads back");
  return 0;
}
