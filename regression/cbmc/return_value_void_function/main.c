int main(void)
{
  int b = 42;
  // No declaration of c is visible: its return type is taken to be int, but
  // the definition below has return type void.
  b = c();
  __CPROVER_assert(b == 42, "b is nondeterministic");
  return 0;
}

void c(void)
{
}
