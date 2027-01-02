int main(void)
{
  int x = 0;
#pragma CPROVER unwind 3
  x = 1;
  while(x < 5)
    ++x;
}
