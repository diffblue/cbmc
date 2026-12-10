// An array of floats that is a member of an element of an array of structs.
struct S
{
  float a[2];
  int i;
};

int main(void)
{
  struct S s[2];
  unsigned i;
  __CPROVER_assume(i < 2);
  float x;
  __CPROVER_assume(x == x);
  s[i].a[1] = x;
  s[i].i = 1;
  struct S t = s[i];
  __CPROVER_assert(t.a[1] == x, "float in an array member");
  return 0;
}
