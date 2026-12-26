// The loop exits through a break in a state in which the loop condition still
// holds.
int main()
{
  unsigned i = 0;
  while(i < 10)
  {
    if(i == 3)
      break;
    i++;
  }
  __CPROVER_assert(i != 3, "must fail: loop exits via break with i == 3");
}
