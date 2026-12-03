// Declarations that are no definitions, and pointers, may name an incomplete
// class type; the definitions come after the class is complete.
struct S;
extern S e;
S *p = 0;
struct H
{
  static S member;
};
S f(S);
struct S
{
  int v;
};
S e{1};
S H::member{2};
S f(S x)
{
  return x;
}
int main()
{
  S local{3};
  __CPROVER_assert(f(local).v == 3, "by value after completion");
  __CPROVER_assert(e.v == 1 && H::member.v == 2, "extern and static member");
  __CPROVER_assert(p == 0, "pointer to the incomplete type");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
