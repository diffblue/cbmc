#include <cmath>
#include <stdfloat>
extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  // GCC defines __STDCPP_FLOAT16_T__ in C++23 mode
  std::float16_t x = 2, y = -1;
  std::float16_t z = std::copysign(x, y);
  std::float16_t n = std::nextafter(x, x);
  __CPROVER_assert(z == -2, "copysign");
  __CPROVER_assert(n == 2, "nextafter");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
