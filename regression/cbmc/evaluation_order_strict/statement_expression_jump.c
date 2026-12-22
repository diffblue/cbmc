int x;
int f(int c)
{
  // the return leaves the expression before the read of x
  return ({
           if(c)
             return 1;
           x = 1;
           0;
         }) +
         x;
}
int main(void)
{
  int c;
  return f(c);
}
