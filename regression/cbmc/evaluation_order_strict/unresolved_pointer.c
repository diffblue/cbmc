int x, y;
int *gp;
// the address of x is taken, so a pointer may point to it
int *px = &x;

int main(void)
{
  int c;
  if(c)
    gp = &y;
  int r = (x = 1) + *gp;
  return r;
}
