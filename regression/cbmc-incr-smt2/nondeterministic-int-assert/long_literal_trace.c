int main()
{
  // The solver prints the value of x, which is needed for the trace, as a
  // binary literal of 60001 digits.
  unsigned __CPROVER_bitvector[60001] x;
  __CPROVER_assert(x == 0, "x is zero");
  return 0;
}
