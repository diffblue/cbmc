int main(void)
{
  int x = 0;
#pragma CPROVER unwind
  while(x < 5)
    ++x;
}
