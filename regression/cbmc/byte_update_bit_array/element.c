union U
{
  __CPROVER_bool b[2][2];
  unsigned char c;
};

int main(void)
{
  union U u;
  unsigned char c0;
  u.c = c0;

  // write one element of the array of arrays, which takes up four bits of the
  // byte
  unsigned i, j;
  __CPROVER_assume(i < 2 && j < 2);
  __CPROVER_bool v;
  u.b[i][j] = v;

#ifdef BIG_ENDIAN
  unsigned char mask = 0x80 >> (2 * i + j);
#else
  unsigned char mask = 1 << (2 * i + j);
#endif
  __CPROVER_assert(
    u.c == (v ? (c0 | mask) : (c0 & ~mask)), "only the bit of u.b[i][j]");
  __CPROVER_assert(u.b[i][j] == v, "u.b[i][j] reads back");
  return 0;
}
