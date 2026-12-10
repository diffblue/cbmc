int main()
{
  int x = 0;
#pragma CPROVER unwind 3
  while(x < 5)
    ++x;
}
