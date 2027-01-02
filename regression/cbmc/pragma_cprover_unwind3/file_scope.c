#pragma CPROVER unwind 3
int g;
int main(void)
{
  while(g < 5)
    ++g;
}
