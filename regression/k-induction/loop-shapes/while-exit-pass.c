// The assertion after the loop holds. Neither case may reach it in a state in
// which the loop has not exited.
int main()
{
  unsigned i = 0;
  while(i < 2)
    i++;
  __CPROVER_assert(i >= 2, "i >= 2 holds at loop exit");
}
