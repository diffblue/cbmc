union U
{
  struct
  {
    unsigned a : 6;
    unsigned b : 4;
    unsigned c : 22;
  } s;
  unsigned char bytes[4];
};

unsigned char nondet_uchar();

int main()
{
  union U u;
  __CPROVER_assume(u.s.b == 0);
  unsigned char v = nondet_uchar();
  __CPROVER_assume(v == 0xff);
  // byte 1 holds bits 8..15: the upper two bits of b, and c's lowest
  ((unsigned char *)&u)[1] = v;
  __CPROVER_assert(u.s.b == 0, "b changed: should fail");
  return 0;
}
