int main()
{
  int c, x = 0;
  if(c)
  {
    int k = 0;
    if(k < 1)
      x = 1;
    else
    {
      x = 2;
      goto out;
    }
  }
out:
  __CPROVER_assert(x != 2, "x is never 2");
  return 0;
}
