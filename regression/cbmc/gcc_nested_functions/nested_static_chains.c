// A nested function in a recursive nested function uses variables of both
// enclosing functions, and is called both directly and through pointers that
// cross activations.
int main(void)
{
  int depth = 0;

  int outer(int n)
  {
    int local = n;

    int inner(int (*k)(void))
    {
      int read(void)
      {
        return local + depth;
      }

      return k ? k() : read();
    }

    int r = 0;
    if(n > 0)
    {
      int read_outer(void)
      {
        return local;
      }

      r = outer(n - 1) + inner(read_outer);
    }

    return r + inner(0);
  }

  depth = 1;
  __CPROVER_assert(outer(1) == 4, "outer(1)");
  return 0;
}
