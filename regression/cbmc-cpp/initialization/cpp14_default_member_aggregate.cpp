// N5008 [dcl.init.aggr]: C++14 aggregate initialization (N3653) of a class
// with a default member initializer
struct S
{
  int x;
  int y = 20;
};

int main()
{
  S s{5};
  __CPROVER_assert(s.x == 5, "x is 5");
  __CPROVER_assert(s.y == 20, "y uses default");
  __CPROVER_assert(s.y != 20, "WRONG (must FAIL)");
  return 0;
}
