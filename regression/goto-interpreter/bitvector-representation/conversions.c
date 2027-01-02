struct S
{
  unsigned u : 3;
  int s : 3;
  _Bool b : 1;
};

enum E
{
  A = 1,
  B = 2
};

enum E g = B;

int main()
{
  int i = 300;
  unsigned char r1 = (unsigned char)i;
  __CPROVER_assert(r1 == 44, "conversion to unsigned char");

  unsigned u = 0xffffffffu;
  int r2 = (int)u;
  __CPROVER_assert(r2 == -1, "conversion to int");

  int m = -1;
  unsigned long long r3 = m;
  __CPROVER_assert(r3 == 0xffffffffffffffffull, "conversion to 64 bits");

  _Bool r4 = i;
  __CPROVER_assert(r4 == 1, "conversion to _Bool");

  struct S s;
  int nine = 9;
  s.u = nine;
  __CPROVER_assert(s.u == 1, "conversion to an unsigned bit-field");
  s.u = 7;
  s.u++;
  __CPROVER_assert(s.u == 0, "increment of an unsigned bit-field");
  int three = 3;
  s.s = three;
  __CPROVER_assert(s.s == 3, "conversion to a signed bit-field");
  s.s = -4;
  __CPROVER_assert(s.s == -4, "negative value of a signed bit-field");
  int two = 2;
  s.b = two;
  __CPROVER_assert(s.b == 1, "conversion to a _Bool bit-field");

  enum E e = (enum E)two;
  __CPROVER_assert(e == B, "conversion to an enum type");
  int r5 = 0;
  switch(e)
  {
  case A:
    r5 = 1;
    break;
  case B:
    r5 = 2;
    break;
  }
  __CPROVER_assert(r5 == 2, "switch on an enum");
  __CPROVER_assert(g == B, "enum with a static initializer");

  return 0;
}
