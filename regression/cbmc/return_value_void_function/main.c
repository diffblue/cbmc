int main(void)
{
  int b = 42;
  // No declaration of c is visible: its return type is taken to be int, but
  // the definition below has return type void.
  b = c();
  __CPROVER_assert(b == 42, "b may differ from 42");
  __CPROVER_assert(b != 42, "b may be 42");
  return 0;
}

void c(void)
{
}
