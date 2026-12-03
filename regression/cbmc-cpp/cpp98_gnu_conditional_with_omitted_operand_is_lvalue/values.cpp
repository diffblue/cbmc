// GNU `x ?: y' evaluates x once.
int calls = 0;
int f()
{
  ++calls;
  return 2;
}
int main()
{
  int i = 1;
  int v = i++ ?: 7;
  __CPROVER_assert(v == 1 && i == 2, "x evaluated once");
  int w = f() ?: 9;
  __CPROVER_assert(w == 2 && calls == 1, "a call evaluated once");
  int z = 0;
  int u = z ?: 4;
  __CPROVER_assert(u == 4, "y when x is zero");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
