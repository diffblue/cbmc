int nondet_int(void);
int g;

void writer(void)
{
  g = 3;
}

int main(void)
{
  // before the thread starts, g is 1 or 2
  if(nondet_int())
    g = 1;
  else
    g = 2;
  int copy = g;

__CPROVER_ASYNC_1:
  writer();

  // the other thread may have written 3; copy is local
  __CPROVER_assert(copy != 3, "copy is not 3");
  __CPROVER_assert(g != 3, "g is not 3");
  return 0;
}
