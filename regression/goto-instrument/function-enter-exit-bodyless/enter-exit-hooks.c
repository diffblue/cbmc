// --function-enter enter --function-exit leave: two different hooks.
int entered, left;

void enter(const char *s)
{
  (void)s;
  ++entered;
}

void leave(const char *s)
{
  (void)s;
  ++left;
}

void f(void)
{
}

int main(void)
{
  f();
  __CPROVER_assert(entered == 2 && left == 1, "main and f entered, f left");
  return 0;
}
