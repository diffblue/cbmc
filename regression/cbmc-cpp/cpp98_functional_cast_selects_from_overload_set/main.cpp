// A functional cast to a function pointer type selects a function from an
// overload set.
typedef unsigned long size_type;
static int which;
void *mc(void *p, int, size_type)
{
  which = 1;
  return p;
}
const void *mc(const void *p, int, size_type)
{
  which = 2;
  return p;
}
typedef void const *(*F)(void const *, int, size_type);
int main()
{
  F f = F(::mc);
  f(0, 0, 0);
  __CPROVER_assert(which == 2, "F(::mc) selects the const overload");
  F g = F(mc);
  which = 0;
  g(0, 0, 0);
  __CPROVER_assert(which == 2, "F(mc) selects the const overload");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
