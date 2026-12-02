// R{i} with R = const int & binds a reference to i.
int main()
{
  using R = const int &;
  int i = 3;
  int x = R{i};
  __CPROVER_assert(x == 3, "R{i} reads i");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
