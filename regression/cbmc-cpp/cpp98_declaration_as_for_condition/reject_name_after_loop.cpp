// The name declared in the condition is not in scope after the loop.
int f(int i)
{
  return 3 - i;
}
int main()
{
  int i = 0;
  for(; int x = f(i); ++i)
  {
  }
  return x;
}
