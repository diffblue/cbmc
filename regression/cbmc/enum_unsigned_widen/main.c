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
enum E nondet_e(void);
unsigned char nondet_uchar(void);

int main(void)
{
  // enum E has underlying type unsigned int
  enum E e = nondet_e();
  __CPROVER_assume(e == A || e == B);
  long long l = e;
  __CPROVER_assert(l > 0, "unsigned enum widened is positive");

  // enum P has underlying type unsigned char. Constrain the byte rather than
  // the enum value: p == X would convert p to int, which is the conversion
  // under test, and a wrong conversion would make the assumption
  // unsatisfiable.
  unsigned char c = nondet_uchar();
  __CPROVER_assume(c == X);
  enum P p = (enum P)c;
  int i = p;
  __CPROVER_assert(i == 200, "packed unsigned enum converts correctly");
  return 0;
}
