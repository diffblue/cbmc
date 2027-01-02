// After the loop i is 2, so the assertion fails. With k = 2 the base case
// reaches the assertion only through the exit assumption after the second
// copy of the loop body.
int main()
{
  unsigned i = 0;
  while(i < 2)
    i++;
  __CPROVER_assert(i < 2, "i < 2 must fail at loop exit");
}
