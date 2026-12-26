// The head of a do-while loop is the first instruction of its body, not a
// guard. After the loop i is 2, so the assertion fails.
int main()
{
  unsigned i = 0;
  do
    i++;
  while(i < 2);
  __CPROVER_assert(i < 2, "i < 2 must fail at loop exit");
}
