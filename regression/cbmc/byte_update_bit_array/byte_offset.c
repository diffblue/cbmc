union U
{
  unsigned __CPROVER_bitvector[3] a[8];
  unsigned char c[3];
};

int main(void)
{
  union U u;
  unsigned char c0, c1, c2;
  u.c[0] = c0;
  u.c[1] = c1;
  u.c[2] = c2;

  // a byte update of the union at offset 1
  unsigned char x;
  ((unsigned char *)&u)[1] = x;

  unsigned k;
  __CPROVER_assume(k < 8);
#ifdef BIG_ENDIAN
  unsigned bits = ((unsigned)c0 << 16) | ((unsigned)x << 8) | c2;
  unsigned element = (bits >> (21 - 3 * k)) & 7;
#else
  unsigned bits = ((unsigned)c2 << 16) | ((unsigned)x << 8) | c0;
  unsigned element = (bits >> (3 * k)) & 7;
#endif
  __CPROVER_assert(u.a[k] == element, "u.a[k] is three bits of u.c");
  return 0;
}
