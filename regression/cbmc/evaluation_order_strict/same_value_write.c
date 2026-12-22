int x;
int main(void)
{
  // undefined (C11 6.5p2), although no value changes
  int r = (x = 0) + x;
  __CPROVER_assert(r == 0, "r == 0");
  return 0;
}
