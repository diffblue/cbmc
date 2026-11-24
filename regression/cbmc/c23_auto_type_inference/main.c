int main(void)
{
  // C23 6.7.10: d has type double
  auto d = 1.5;
  __CPROVER_assert(d == 1.5, "d keeps its value");
  __CPROVER_assert(sizeof(d) == sizeof(double), "d is a double");
  return 0;
}
