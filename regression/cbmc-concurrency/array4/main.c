// Two threads write the same member of different elements of an array of
// structs, each at an index that symbolic execution cannot determine. The
// left-hand side of each write is a member of an array element. Each
// write updates that member of all elements, so it must be atomic, or one
// thread's write is lost.
struct s
{
  int x;
  int y;
};
struct s a[2];
_Bool done[2];
int idx[2] = {0, 1};

void worker(int k)
{
  a[idx[k]].x = 1;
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
  __CPROVER_assert(a[0].x == 1 && a[1].x == 1, "both writes visible");
  __CPROVER_assert(a[0].x != 1, "reachable");
  return 0;
}
