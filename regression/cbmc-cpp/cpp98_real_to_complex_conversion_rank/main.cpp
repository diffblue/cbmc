#include <complex>
extern "C" void __CPROVER_assert(bool, const char *);
typedef std::complex<double> entry;
int f(_Complex double)
{
  return 1;
}
int f(double)
{
  return 2;
}
int main()
{
  entry a = 0;
  entry b = (entry)0;
  bool nz = a != (entry)0;
  entry c = nz ? b : 0;
  __CPROVER_assert(c.real() == 0 && !nz, "complex from int");
  __CPROVER_assert(f(0) == 2, "f(double) is chosen");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
