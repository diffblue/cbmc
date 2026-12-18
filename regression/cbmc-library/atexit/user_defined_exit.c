// A program may define a function of its own named exit (when it does not use
// the C library's, e.g. a freestanding program): the return from main calls
// the registered functions without calling it.
int atexit(void (*)(void));

int exits = 0;

void exit(void)
{
  ++exits;
}

void handler(void)
{
  __CPROVER_assert(exits == 1, "called once, at the return from main");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

int main(void)
{
  atexit(handler);
  exit();
  return 0;
}
