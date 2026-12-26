// The program from issue #5357: the nested loop has no bound.
int nondet_condition();
int main()
{
  int i = 0;
  int j = 0;
  while(i < 10)
  {
    while(nondet_condition() == 0)
    {
      j++;
      if(j == 10)
        j = 0;
    }
    __CPROVER_assert(j < 11, "should hold");
    i++;
  }
}
