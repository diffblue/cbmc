int main()
{
  int x = 1;
  // Symbolic execution simplifies this assertion to true, which leaves no
  // verification condition for the solver.
  __CPROVER_assert(x == 1, "simplified to true");
  return 0;
}
