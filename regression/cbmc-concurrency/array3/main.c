// Two threads write different two-byte parts of an array through a
// pointer to short, each at an index that symbolic execution cannot
// determine. The left-hand side of each write is a byte extract. Each
// write updates all elements of the array, so it must be atomic, or one
// thread's write is lost.
char a[4];
_Bool done[2];
int idx[2] = {0, 2};

void worker(int k)
{
  *(short *)&a[idx[k]] = 0x0101;
  done[k] = 1;
}

int main()
{
  for(int k = 0; k < 2; k++)
  {
  __CPROVER_ASYNC_1:
    worker(k);
  }
  __CPROVER_assume(done[0] && done[1]);
  __CPROVER_assert(a[0] == 1 && a[2] == 1, "both writes visible");
  __CPROVER_assert(a[0] != 1, "reachable");
  return 0;
}
