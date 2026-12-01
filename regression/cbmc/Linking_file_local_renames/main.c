#include <assert.h>

static int helper(void)
{
  return 0;
}

int value1(void);
int value2(void);
int value3(void);
int value4(void);
int value5(void);

int main()
{
  assert(helper() == 0);
  assert(value1() == 1);
  assert(value2() == 2);
  assert(value3() == 3);
  assert(value4() == 4);
  assert(value5() == 5);
  return 0;
}
