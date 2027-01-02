int main(void)
{
  int x = 0;
  do
    ++x;
#pragma CPROVER unwind 3
  while(x < 5);
}
