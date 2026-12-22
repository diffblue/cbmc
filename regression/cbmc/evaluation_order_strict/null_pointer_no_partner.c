int y, flag;
int *gp;

int g(void)
{
  if(flag)
    y = 1;
  return 0;
}

int main(void)
{
  // gp is null: the read of *gp accesses no memory, and neither does g,
  // which is unordered with it, on this path
  int r = *gp + g();
  return r;
}
