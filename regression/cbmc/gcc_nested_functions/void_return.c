// A nested function whose return type (here void) differs from the enclosing
// function's return type (here int) must not clobber the enclosing function's
// return type, else goto conversion fails with "function has return void but a
// return statement returning signed int".
int main(void)
{
  int x = 0;

  void set_x(void)
  {
    x = 1;
  }

  set_x();

  __CPROVER_assert(x == 1, "nested void function updated captured variable");

  return 0;
}
