struct S
{
  __CPROVER_bool x;
  __CPROVER_bool y;
  unsigned char z;
};

union U
{
  struct S s;
  unsigned char c[2];
};

union V
{
  struct S a[2];
  unsigned char c[4];
};

// the bit of a byte that bit k of the byte in memory order is
#ifdef BIG_ENDIAN
#  define BIT(k) (0x80 >> (k))
#else
#  define BIT(k) (1 << (k))
#endif

int main(void)
{
  union U u;
  unsigned char c0, c1;
  u.c[0] = c0;
  u.c[1] = c1;

  // write one member of the struct, which takes up one bit of the first byte;
  // the byte update of the union has the whole struct as its value
  __CPROVER_bool v;
  u.s.y = v;
  unsigned char b0 = v ? (c0 | BIT(1)) : (c0 & ~BIT(1));
  __CPROVER_assert(u.c[0] == b0, "only the bit of u.s.y");
  __CPROVER_assert(u.c[1] == c1, "u.c[1] unchanged");
  __CPROVER_assert(u.s.y == v, "u.s.y reads back");

  // a byte update of the union at an offset that is not constant
  unsigned i;
  __CPROVER_assume(i < 2);
  unsigned char d;
  ((unsigned char *)&u)[i] = d;
  if(i == 0)
    b0 = d;
  __CPROVER_assert(u.c[0] == b0, "u.c[0] after the write");
  __CPROVER_assert(u.c[1] == (i == 1 ? d : c1), "u.c[1] after the write");
  __CPROVER_assert(u.s.x == ((b0 & BIT(0)) != 0), "u.s.x is a bit of u.c[0]");
  __CPROVER_assert(u.s.y == ((b0 & BIT(1)) != 0), "u.s.y is a bit of u.c[0]");

  // a byte update of an array of such structs at an offset that is not
  // constant
  union V w;
  unsigned j;
  __CPROVER_assume(j < 4);
  unsigned char e;
  w.c[j] = e;
  __CPROVER_assert(w.c[j] == e, "w.c[j] reads back");
  __CPROVER_assert(
    j != 2 || w.a[1].y == ((e & BIT(1)) != 0), "w.a[1].y is a bit of w.c[2]");
  return 0;
}
