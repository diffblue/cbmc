int g;
int h;
int a[2];

void thread(void)
{
  // written before the spawn: on both branches, and twice
  __CPROVER_assert(g == 2, "g as written before the spawn");
  __CPROVER_assert(a[1] == 5, "a[1] as written before the spawn");
  // written again after the spawn, so either value may be read
  __CPROVER_assert(h == 0, "h before the write after the spawn");
}

int main(void)
{
  int c;
  g = 1;
  if(c)
    g = 2;
  else
    g = 2;
  a[1] = 4;
  a[1] = 5;
  h = 0;
__CPROVER_ASYNC_1:
  thread();
  h = 1;
  return 0;
}
