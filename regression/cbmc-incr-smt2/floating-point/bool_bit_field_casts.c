enum E
{
  NEG = -3,
  POS = 3
};
enum U
{
  SMALL = 1,
  LARGE = 40
};

struct S
{
  signed int s : 6;
  unsigned int u : 6;
  _Bool b1 : 1;
  unsigned int u1 : 1;
  signed int s3 : 3;
  unsigned char c5 : 5;
  enum E e : 6;
  enum U eu : 6;
};

int nondet_int(void);
float nondet_float(void);

int main()
{
  _Bool b = nondet_int() != 0;
  double e = b;
  __CPROVER_assert(e == 0.0 || e == 1.0, "bool to double");
  __CPROVER_assert(b || e == 0.0, "false is zero");
  __CPROVER_assert(e != 1.0, "can be one");

  float m = nondet_float();
  __CPROVER_assume(m == -0.0f);
  _Bool mb = m;
  __CPROVER_assert(!mb, "negative zero is false");
  float h = nondet_float();
  __CPROVER_assume(h == 0.5f);
  _Bool hb = h;
  __CPROVER_assert(hb, "one half is true");

  struct S x;
  __CPROVER_assume(x.s == -3 && x.u == 30);
  float fs = x.s, fu = x.u;
  __CPROVER_assert(fs == -3.0f, "signed bit-field to float");
  __CPROVER_assert(fu == 30.0f, "unsigned bit-field to float");
  float g = nondet_float();
  __CPROVER_assume(g == -2.5f);
  x.s = g;
  __CPROVER_assert(x.s == -2, "float to signed bit-field");

  // bit-fields of one bit, and of fewer bits than any integer type
  __CPROVER_assume(x.b1 == 1 && x.u1 == 1 && x.s3 == -3 && x.c5 == 31);
  float fb1 = x.b1, fu1 = x.u1, fs3 = x.s3, fc5 = x.c5;
  __CPROVER_assert(fb1 == 1.0f, "_Bool bit-field to float");
  __CPROVER_assert(fu1 == 1.0f, "1-bit unsigned bit-field to float");
  __CPROVER_assert(fs3 == -3.0f, "3-bit signed bit-field to float");
  __CPROVER_assert(fc5 == 31.0f, "5-bit unsigned char bit-field to float");
  x.b1 = m;
  __CPROVER_assert(x.b1 == 0, "negative zero to _Bool bit-field");
  x.b1 = h;
  __CPROVER_assert(x.b1 == 1, "one half to _Bool bit-field");
  float k = nondet_float();
  __CPROVER_assume(k == 1.75f);
  x.u1 = k;
  __CPROVER_assert(x.u1 == 1, "float to 1-bit unsigned bit-field");

  // enumerations, and bit-fields of enumeration type
  __CPROVER_assume(x.e == NEG && x.eu == LARGE);
  float fe = x.e;
  double deu = x.eu;
  __CPROVER_assert(fe == -3.0f, "signed enum bit-field to float");
  __CPROVER_assert(deu == 40.0, "unsigned enum bit-field to double");
  float p = nondet_float();
  __CPROVER_assume(p == 3.25f);
  x.e = (enum E)p;
  __CPROVER_assert(x.e == POS, "float to enum bit-field");
  enum E ne;
  __CPROVER_assume(ne == NEG);
  float fne = ne;
  __CPROVER_assert(fne == -3.0f, "signed enum to float");
  enum U nu;
  __CPROVER_assume(nu == LARGE);
  double dnu = nu;
  __CPROVER_assert(dnu == 40.0, "unsigned enum to double");
  enum E pe = (enum E)p;
  __CPROVER_assert(pe == POS, "float to enum");

  return 0;
}
