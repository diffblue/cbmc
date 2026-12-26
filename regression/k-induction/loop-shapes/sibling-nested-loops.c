// Two sibling outer loops, each containing a nested loop. Processing the first
// outer loop changes the goto program; if that erased instructions, the
// iterators that the natural-loops analysis holds for the second outer loop
// would be invalid.
int main()
{
  unsigned i = 0, j;
  while(i < 2)
  {
    j = 0;
    while(j < 2)
      j++;
    __CPROVER_assert(j == 2, "inner loop A terminates at 2");
    i++;
  }

  unsigned m = 0, n;
  while(m < 2)
  {
    n = 0;
    while(n < 2)
      n++;
    __CPROVER_assert(n == 2, "inner loop B terminates at 2");
    m++;
  }
}
