// The only assertion is inside the nested loop; it fails when i == 1.
int main()
{
  unsigned i = 0, j;
  while(i < 2)
  {
    j = 0;
    while(j < 2)
    {
      __CPROVER_assert(i < 1, "must fail: violated when i == 1");
      j++;
    }
    i++;
  }
}
