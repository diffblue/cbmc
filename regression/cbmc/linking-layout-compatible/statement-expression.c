struct P
{
  int a;
  int b;
};
struct P mk(void);
int get(void);

int main()
{
  // the value of the last statement of a statement expression is used
  struct P p = (
    {
      mk();
    });
  __CPROVER_assert(p.a == 1 && p.b == 2, "p.a == 1 && p.b == 2");
  int r = ({ get(); });
  __CPROVER_assert(r == -1, "r == -1");
  return 0;
}
