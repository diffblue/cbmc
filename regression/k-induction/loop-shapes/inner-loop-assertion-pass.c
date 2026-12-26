// The only assertion is inside the nested loop, and it holds.
int main()
{
  unsigned i = 0, j;
  while(i < 2)
  {
    j = 0;
    while(j < 2)
    {
      __CPROVER_assert(j < 2, "holds");
      j++;
    }
    i++;
  }
}
