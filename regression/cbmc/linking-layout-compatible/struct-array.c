struct P
{
  int a;
  int b;
};
extern struct P g;

int main()
{
  __CPROVER_assert(g.b == 2, "g.b == 2");
  return 0;
}
