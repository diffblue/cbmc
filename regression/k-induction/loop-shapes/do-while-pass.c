// The head of a do-while loop is the first instruction of its body, not a
// guard, and the loop condition is in the backedge.
int main()
{
  unsigned i = 0;
  do
    i++;
  while(i < 2);
  __CPROVER_assert(i >= 2, "i >= 2 holds at loop exit");
}
