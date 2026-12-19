struct S
{
  unsigned a : 6;
  unsigned b : 4;
  unsigned c : 22;
};

unsigned char nondet_uchar();

int main()
{
  struct S s;
  __CPROVER_assume(s.b == 0);
  unsigned char v = nondet_uchar();
  __CPROVER_assume(v == 0xff);
  // byte 1 holds bits 8..15: the upper two bits of b, and c's lowest
  ((unsigned char *)&s)[1] = v;
  __CPROVER_assert(s.b == 0, "b changed: should fail");
  return 0;
}
