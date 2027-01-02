int main(void)
{
  int k = 0;
#pragma CPROVER unwind 2
  while(k < 5)
    ++k;

  int m = 0;
  while(m < 4)
    ++m;
}
