// constinit requires constant initialization but does not make the variable
// const.
constinit int g = 3;
consteval int sq(int x)
{
  return x * x;
}
constinit int h = sq(3);
const int k = 3;
constinit int b = k + 1;
constinit const char *s = "ab";
int counter()
{
  static constinit int n = 0;
  return ++n;
}
int main()
{
  g = 1;
  __CPROVER_assert(g == 1, "constinit object is modifiable");
  h += 1;
  __CPROVER_assert(h == 10, "constinit from consteval is modifiable");
  constexpr int k = sq(4);
  __CPROVER_assert(k == 16, "constexpr from consteval");
  __CPROVER_assert(b == 4, "initialized from a const variable");
  s = "c";
  __CPROVER_assert(s[0] == 'c', "constinit pointer is modifiable");
  counter();
  __CPROVER_assert(counter() == 2, "block-scope static constinit");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
