// A pointer to a nested function passed to, and called by, another function.
void call(void (*f)(void))
{
  f();
}

int main(void)
{
  int x = 0;

  void set_x(void)
  {
    x = 1;
  }

  call(set_x);

  __CPROVER_assert(x == 1, "nested function called through a pointer");

  return 0;
}
