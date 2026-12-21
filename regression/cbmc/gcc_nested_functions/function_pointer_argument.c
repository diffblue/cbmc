// Pointers to nested functions passed to, and called by, another function.
void call(void (*f)(void))
{
  f();
}

int counter;

int main(void)
{
  int x = 0;

  void set_x(void)
  {
    x = 1;
  }

  // does not use any local variables of main
  void increment_counter(void)
  {
    ++counter;
  }

  // uses local variables of main via set_x
  void indirect(void)
  {
    set_x();
  }

  call(set_x);
  __CPROVER_assert(x == 1, "nested function called through a pointer");

  call(increment_counter);
  __CPROVER_assert(counter == 1, "counter incremented");

  x = 0;
  call(indirect);
  __CPROVER_assert(x == 1, "nested function called via another one");

  return 0;
}
