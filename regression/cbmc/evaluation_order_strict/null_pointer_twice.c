int *p;

int f(void)
{
  *p = 1;
  return 0;
}

int main(void)
{
  // both calls write through the null pointer p: undefined in either order,
  // but not a conflict, as an access through a null pointer accesses no
  // memory
  return f() + f();
}
