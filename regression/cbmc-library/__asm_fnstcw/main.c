#include <assert.h>
#include <fenv.h>

int main()
{
  unsigned short cw;
#ifdef __GNUC__
  __asm__("fnstcw %0" : "=m"(cw));
#else
  __asm { fnstcw cw; }
#endif
  assert((cw & 0xc00) == 0);
  fesetround(FE_UPWARD);
#ifdef __GNUC__
  __asm__("fnstcw %0" : "=m"(cw));
#else
  __asm { fnstcw cw; }
#endif
  assert((cw & 0xc00) == 0x800);
}
