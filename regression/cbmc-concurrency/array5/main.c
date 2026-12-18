// Two threads write different elements of one of two arrays through a
// pointer that may point to either, each at an index that symbolic
// execution cannot determine. The left-hand side of each write is a
// conditional over two array elements. Each write updates all elements
// of the array, so it must be atomic, or one thread's write is lost.
_Bool nondet_bool();

char a[2];
char b[2];
char *p;
_Bool done[2];
int idx[2] = {0, 1};

void worker(int k)
{
  p[idx[k]] = 1;
  done[k] = 1;
}

int main()
{
  p = nondet_bool() ? a : b;
  for(int k = 0; k < 2; k++)
  {
  __CPROVER_ASYNC_1:
    worker(k);
  }
  __CPROVER_assume(done[0] && done[1]);
  __CPROVER_assert(p[0] == 1 && p[1] == 1, "both writes visible");
  __CPROVER_assert(p[0] != 1, "reachable");
  return 0;
}
