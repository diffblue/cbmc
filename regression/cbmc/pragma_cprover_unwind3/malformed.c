int main(void)
{
  int x = 0;
#pragma CPROVER unwind x
  while(x < 5)
    ++x;
}
