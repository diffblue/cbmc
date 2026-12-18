enum __attribute__((packed)) Q
{
  M = -100,
  N = 1
};
enum S
{
  U = -1,
  V = 1
};
signed char nondet_schar(void);
int nondet_int(void);

typedef __CPROVER_fixedbv[64][16] fixed;

int main(void)
{
  // enum Q has underlying type signed char. As in main.c, constrain the
  // value before it is converted to the enumeration, so that a wrong
  // conversion of the enumeration cannot make the assumption unsatisfiable.
  signed char s = nondet_schar();
  __CPROVER_assume(s == M || s == N);
  enum Q q = (enum Q)s;
  int i = q;
  __CPROVER_assert(i == -100 || i == 1, "packed signed enum is sign-extended");

  // enum S has underlying type int
  int t = nondet_int();
  __CPROVER_assume(t == U || t == V);
  enum S e = (enum S)t;
  long long l = e;
  __CPROVER_assert(l == -1 || l == 1, "signed enum is sign-extended");
  fixed f = e;
  __CPROVER_assert(f == -1 || f == 1, "signed enum converts to fixedbv");
  return 0;
}
