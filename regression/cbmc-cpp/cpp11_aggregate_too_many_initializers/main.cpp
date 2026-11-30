// N5008 [dcl.init.aggr]/14: an initializer-list is ill-formed if the number
// of initializer-clauses exceeds the number of elements to initialize
struct P
{
  int x;
  int y;
};

int main()
{
#if FORM == 1
  P p{1, 2, 3};
#elif FORM == 2
  P p = {1, 2, 3};
#elif FORM == 3
  P p = P{1, 2, 3};
#else
  P p{1, 2};
#endif
  __CPROVER_assert(p.x == 1 && p.y == 2, "elements");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
