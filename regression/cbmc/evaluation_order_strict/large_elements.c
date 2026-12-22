struct big
{
  int v[8];
} a[2], src;

int set(int *p)
{
  *p = 1;
  return 0;
}

int copy(struct big *d)
{
  *d = src;
  return 0;
}

int main(void)
{
  int r = copy(&a[0]) + a[1].v[0];
  int q = copy(&a[1]) + set(&a[0].v[7]);
  return r + q;
}
