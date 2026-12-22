int x;
int main(void)
{
  // B may read x between the two writes of the comma expression
  int r = (x = 1, x = 0) + x;
  __CPROVER_assert(r == 0, "r == 0");
  return 0;
}
