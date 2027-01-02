#include <assert.h>

int main(void)
{
  int evaluations = 0;
  int a[evaluations++ * 0 + 1];
  assert(evaluations == 1);
  assert(sizeof(a) == sizeof(int));

  int b[(evaluations == 1 ? evaluations++ : (evaluations += 10)) * 0 + 2];
  assert(evaluations == 2);
  assert(sizeof(b) == 2 * sizeof(int));
}
