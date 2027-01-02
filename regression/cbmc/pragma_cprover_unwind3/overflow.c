int main(void)
{
  int x = 0;
#pragma CPROVER unwind 99999999999999999999999
  while(x < 5)
    ++x;
}
