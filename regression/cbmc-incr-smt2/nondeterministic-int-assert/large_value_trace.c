int main()
{
  // The solver prints the value of x, which is needed for the trace, with more
  // than 3000 characters.
  unsigned __CPROVER_bitvector[3001] x;
  __CPROVER_assert(x == 0, "x is zero");
  return 0;
}
