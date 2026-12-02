// Each thread has its own floating-point environment.
#include <fenv.h>
#include <pthread.h>
volatile float twentyfive = 25.0f;
pthread_t t;
void *set_upward(void *)
{
  fesetround(FE_UPWARD);
  return nullptr;
}
int main()
{
  pthread_create(&t, nullptr, set_upward, nullptr);
  pthread_join(t, nullptr);
  __CPROVER_assert(fegetround() == FE_TONEAREST, "main's rounding mode");
  float x = 1.0f / twentyfive;
  __CPROVER_assert(x == 0x1.47ae14p-5f, "1/25 rounded to nearest");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
