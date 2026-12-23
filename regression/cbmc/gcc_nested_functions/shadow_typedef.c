typedef int h;

int main(void)
{
  // a nested function shadowing the global typedef `h`
  int h(void)
  {
    return 1;
  }

  __CPROVER_assert(h() == 1, "nested function shadowing a typedef");

  return 0;
}

// `h` must still be a typedef name here
h g(void)
{
  h y = 2;
  return y;
}
