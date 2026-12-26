enum E
{
  A = 0x80000000u,
  B = 1
};
enum __attribute__((packed)) P
{
  X = 200,
  Y = 1
};
unsigned nondet_uint(void);
unsigned char nondet_uchar(void);

typedef __CPROVER_fixedbv[64][16] fixed;

int main(void)
{
  // enum E has underlying type unsigned int
  unsigned u = nondet_uint();
  __CPROVER_assume(u == A || u == B);
  enum E e = (enum E)u;
  fixed f = e;
  __CPROVER_assert(f > 0, "unsigned enum converts to a positive fixedbv");

  // enum P has underlying type unsigned char
  unsigned char c = nondet_uchar();
  __CPROVER_assume(c == X);
  enum P p = (enum P)c;
  fixed g = p;
  __CPROVER_assert(g == 200, "packed unsigned enum converts to fixedbv");
  return 0;
}
