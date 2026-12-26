#define CHECK(x)                                                               \
  do                                                                           \
  {                                                                            \
    __CPROVER_assert(x, "check");                                              \
  } while(0)

int main()
{
  int sum = 0;
  CHECK(sum == 0);
  // clang-format off
check: do { sum++; } while(0);
  // clang-format on
  for(int i = 0; i < 4; i++)
    sum += i;
  return sum;
}
