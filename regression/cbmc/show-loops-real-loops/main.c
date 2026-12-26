#define CHECK(x)                                                               \
  do                                                                           \
  {                                                                            \
    __CPROVER_assert(x, "check");                                              \
  } while(0)

int main()
{
  int a[4];
  int sum = 0;
  CHECK(sum == 0);
  for(int i = 0; i < 4; i++)
  {
    for(int j = 0; j < 2; j++)
      sum += a[i];
  }
  CHECK(sum >= 0 || sum < 0);
  int k = 0;
  while(k < 3)
    k++;
  return sum + k;
}
