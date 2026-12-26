struct S
{
  int a;
  int b;
};

union U
{
  int i;
  float f;
};

struct V
{
  int tag;
  union U u;
};

int f(struct S s)
{
  return s.a == s.b;
}

int main()
{
  int x;
  __CPROVER_assume(x < 100);
  int r = 0;
  // the fields of f's parameter s are no longer live after the call
  if(x > 0)
    r = f((struct S){x, 1});
  // nor are the fields of v (and the union v.u itself) after the block
  if(x > 1)
  {
    struct V v;
    v.tag = 1;
    v.u.i = x;
    r = r + v.u.i;
  }
  if(x > 2)
    r = r + 1;
  __CPROVER_assert(x <= 2 || r == x + 1, "r");
  return 0;
}
