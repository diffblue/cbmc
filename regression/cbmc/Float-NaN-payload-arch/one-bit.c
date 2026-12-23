#include <math.h>

// NaN results in a format with a single fraction bit (e = 2, f = 1), whose
// NaNs are 0x7 and 0xF. With the encoding of HPPA, SH-4 and legacy MIPS, in
// which a NaN is signalling if the most significant fraction bit is set,
// these NaNs are signalling, and quieting cannot clear the only fraction
// bit: the default NaN and the quieted NaN keep it set, and converting such
// a NaN to float gives a NaN with the second fraction bit set, as converting
// a quiet NaN to a narrower format does (see hppa.desc).
typedef __CPROVER_floatbv[4][1] tiny_t;

#ifdef NONDET
tiny_t nondet_tiny(void);
#endif

int main(void)
{
#ifdef NONDET
  tiny_t zero = nondet_tiny(), n = nondet_tiny();
  __CPROVER_assume(zero == 0);
  __CPROVER_assume(n != n);
#else
  tiny_t zero = 0;
  tiny_t n = (tiny_t)NAN;
#endif
  union
  {
    float f;
    unsigned int i;
  } u;

  tiny_t d = zero / zero;
  __CPROVER_assert(d != d, "0_div_0");
  u.f = d;
  __CPROVER_assert((u.i & 0x7FFFFFFFu) == 0x7FA00000u, "float_0_div_0");

  tiny_t s = n + n;
  __CPROVER_assert(s != s, "n_plus_n");
  u.f = s;
  __CPROVER_assert((u.i & 0x7FFFFFFFu) == 0x7FA00000u, "float_n_plus_n");

  u.f = n;
  __CPROVER_assert((u.i & 0x7FFFFFFFu) == 0x7FA00000u, "float_n");

  u.f = NAN;
  tiny_t c = u.f;
  __CPROVER_assert(c != c, "tiny_NAN");

  __CPROVER_assert(0, "the end is reachable");
  return 0;
}
