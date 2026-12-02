// constinit requires constant initialization but does not make the variable
// const.
constinit int g = 3;
consteval int sq(int x)
{
  return x * x;
}
constinit int h = sq(3);
int main()
{
  g = 1;
  __CPROVER_assert(g == 1, "constinit object is modifiable");
  h += 1;
  __CPROVER_assert(h == 10, "constinit from consteval is modifiable");
  constexpr int k = sq(4);
  __CPROVER_assert(k == 16, "constexpr from consteval");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
