int main(void)
{
  int x = 0;
#pragma CPROVER check push
#pragma CPROVER unwind 2
#pragma CPROVER check pop
  while(x < 5)
    ++x;
}
