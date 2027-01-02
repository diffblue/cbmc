// A loop with a nested loop, both with constant bounds; the assertion follows
// the nested loop.
int main()
{
  unsigned i = 0;
  unsigned j;
  while(i < 2)
  {
    j = 0;
    while(j < 2)
    {
      j++;
    }
    __CPROVER_assert(j == 2, "inner loop terminates at 2");
    i++;
  }
}
