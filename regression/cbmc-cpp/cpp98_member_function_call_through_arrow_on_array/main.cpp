// `a->f()' with an array a of class type calls f on its first element.
struct M
{
  int x;
  int f() const
  {
    return x + 1;
  }
};
int main()
{
  M ma[3] = {{4}, {5}, {6}};
  __CPROVER_assert(ma->f() == 5, "ma->f() on M[3]");
  const M one[1] = {{8}};
  __CPROVER_assert(one->f() == 9, "one->f() on const M[1]");
  M grid[2][2] = {{{1}, {2}}, {{3}, {4}}};
  __CPROVER_assert(grid[1]->f() == 4, "grid[1]->f() on a row");
  M(&ref)[3] = ma;
  __CPROVER_assert(ref->f() == 5, "ref->f() on a reference to an array");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
