/* FUNCTION: fabs */

double fabs(double d)
{
  return __CPROVER_fabs(d);
}

/* FUNCTION: fabsl */

long double fabsl(long double d)
{
  return __CPROVER_fabsl(d);
}

/* FUNCTION: fabsf */

float fabsf(float f)
{
  return __CPROVER_fabsf(f);
}

/* FUNCTION: __builtin_fabs */

double __builtin_fabs(double d)
{
  return __CPROVER_fabs(d);
}

/* FUNCTION: __builtin_fabsl */

long double __builtin_fabsl(long double d)
{
  return __CPROVER_fabsl(d);
}

/* FUNCTION: __builtin_fabsf */

float __builtin_fabsf(float f)
{
  return __CPROVER_fabsf(f);
}

/* FUNCTION: __CPROVER_isgreaterf */

int __CPROVER_isgreaterf(float f, float g) { return f > g; }

/* FUNCTION: __CPROVER_isgreaterd */

int __CPROVER_isgreaterd(double f, double g) { return f > g; }

/* FUNCTION: __CPROVER_isgreaterequalf */

int __CPROVER_isgreaterequalf(float f, float g) { return f >= g; }

/* FUNCTION: __CPROVER_isgreaterequald */

int __CPROVER_isgreaterequald(double f, double g) { return f >= g; }

/* FUNCTION: __CPROVER_islessf */

int __CPROVER_islessf(float f, float g) { return f < g;}

/* FUNCTION: __CPROVER_islessd */

int __CPROVER_islessd(double f, double g) { return f < g;}

/* FUNCTION: __CPROVER_islessequalf */

int __CPROVER_islessequalf(float f, float g) { return f <= g; }

/* FUNCTION: __CPROVER_islessequald */

int __CPROVER_islessequald(double f, double g) { return f <= g; }

/* FUNCTION: __CPROVER_islessgreaterf */

int __CPROVER_islessgreaterf(float f, float g) { return (f < g) || (f > g); }

/* FUNCTION: __CPROVER_islessgreaterd */

int __CPROVER_islessgreaterd(double f, double g) { return (f < g) || (f > g); }

/* FUNCTION: __CPROVER_isunorderedf */

int __CPROVER_isunorderedf(float f, float g)
{
  return __CPROVER_isnanf(f) || __CPROVER_isnanf(g);
}

/* FUNCTION: __CPROVER_isunorderedd */

int __CPROVER_isunorderedd(double f, double g)
{
  return __CPROVER_isnand(f) || __CPROVER_isnand(g);
}

/* FUNCTION: isfinite */

#undef isfinite

int isfinite(double d) { return __CPROVER_isfinited(d); }

/* FUNCTION: __finite */

int __finite(double d) { return __CPROVER_isfinited(d); }

/* FUNCTION: __finitef */

int __finitef(float f) { return __CPROVER_isfinitef(f); }

/* FUNCTION: __finitel */

int __finitel(long double ld) { return __CPROVER_isfiniteld(ld); }

/* FUNCTION: __isfinite */

int __isfinite(double d)
{
  return __CPROVER_isfinited(d);
}

/* FUNCTION: __isfinited */

int __isfinited(double d)
{
  return __CPROVER_isfinited(d);
}

/* FUNCTION: __isfinitef */

int __isfinitef(float f)
{
  return __CPROVER_isfinitef(f);
}

/* FUNCTION: __isfinitel */

int __isfinitel(long double ld)
{
  return __CPROVER_isfiniteld(ld);
}

/* FUNCTION: isinf */

#undef isinf

int isinf(double d)
{
  return __CPROVER_isinfd(d);
}

/* FUNCTION: __isinf */

int __isinf(double d)
{
  return __CPROVER_isinfd(d);
}

/* FUNCTION: isinff */

int isinff(float f)
{
  return __CPROVER_isinff(f);
}

/* FUNCTION: __isinff */

int __isinff(float f)
{
  return __CPROVER_isinff(f);
}

/* FUNCTION: isinfl */

int isinfl(long double ld)
{
  return __CPROVER_isinfld(ld);
}

/* FUNCTION: __isinfl */

int __isinfl(long double ld)
{
  return __CPROVER_isinfld(ld);
}

/* FUNCTION: __isinfd */

int __isinfd(double d)
{
  return __CPROVER_isinfd(d);
}

/* FUNCTION: isnan */

#undef isnan

int isnan(double d)
{
  return __CPROVER_isnand(d);
}

/* FUNCTION: __isnan */

int __isnan(double d)
{
  return __CPROVER_isnand(d);
}

/* FUNCTION: __isnanf */

int __isnanf(float f)
{
  return __CPROVER_isnanf(f);
}

/* FUNCTION: isnanf */

int isnanf(float f)
{
  return __CPROVER_isnanf(f);
}

/* FUNCTION: isnanl */

int isnanl(long double ld)
{
  return __CPROVER_isnanld(ld);
}

/* FUNCTION: __isnanl */

int __isnanl(long double ld)
{
  return __CPROVER_isnanld(ld);
}

/* FUNCTION: __isnand */

int __isnand(double d)
{
  return __CPROVER_isnand(d);
}

/* FUNCTION: __issignaling */

int __issignaling(double d)
{
__CPROVER_hide:;
  // glibc's issignaling for double (sysdeps/ieee754/dbl-64/s_issignaling.c):
  // a NaN is signalling if its most significant fraction bit is clear, or,
  // with HIGH_ORDER_BIT_IS_SET_FOR_SNAN (HPPA and legacy MIPS), set
  union
  {
    double d;
    unsigned long long i;
  } u = {d};
  int bit_is_set = (u.i >> 51) & 1;
#ifdef __CPROVER_GLIBC_SIGNALLING_NAN_BIT_IS_ONE
  return __CPROVER_isnand(d) && bit_is_set;
#else
  return __CPROVER_isnand(d) && !bit_is_set;
#endif
}

/* FUNCTION: __issignalingf */

int __issignalingf(float f)
{
__CPROVER_hide:;
  // as __issignaling (sysdeps/ieee754/flt-32/s_issignalingf.c)
  union
  {
    float f;
    unsigned int i;
  } u = {f};
  int bit_is_set = (u.i >> 22) & 1;
#ifdef __CPROVER_GLIBC_SIGNALLING_NAN_BIT_IS_ONE
  return __CPROVER_isnanf(f) && bit_is_set;
#else
  return __CPROVER_isnanf(f) && !bit_is_set;
#endif
}

/* FUNCTION: __issignalingl */

#ifndef __CPROVER_LIMITS_H_INCLUDED
#  include <limits.h>
#  define __CPROVER_LIMITS_H_INCLUDED
#endif

// as __issignaling (sysdeps/ieee754/ldbl-128/s_issignalingl.c), for the
// format of CBMC's long double: that of double if long double has 64 bits,
// and otherwise one with 15 exponent bits (see long_double_type)
int __issignalingl(long double ld)
{
__CPROVER_hide:;
#ifdef LIBRARY_CHECK
  __extension__ typedef unsigned __int128 bitst;
#else
  typedef unsigned __CPROVER_bitvector[CHAR_BIT * sizeof(long double)] bitst;
#endif
  union
  {
    long double ld;
    bitst i;
  } u = {ld};
  const int fraction_bits = sizeof(long double) == sizeof(double)
                              ? 52
                              : CHAR_BIT * (int)sizeof(long double) - 16;
  int bit_is_set = (int)((u.i >> (fraction_bits - 1)) & 1);
#ifdef __CPROVER_GLIBC_SIGNALLING_NAN_BIT_IS_ONE
  return __CPROVER_isnanld(ld) && bit_is_set;
#else
  return __CPROVER_isnanld(ld) && !bit_is_set;
#endif
}

/* FUNCTION: isnormal */

#undef isnormal

int isnormal(double d)
{
  return __CPROVER_isnormald(d);
}

/* FUNCTION: __isnormalf */

int __isnormalf(float f)
{
  return __CPROVER_isnormalf(f);
}

/* FUNCTION: __builtin_isinf */

int __builtin_isinf(double d)
{
  return __CPROVER_isinfd(d);
}

/* FUNCTION: __builtin_isinff */

int __builtin_isinff(float f)
{
  return __CPROVER_isinff(f);
}

/* FUNCTION: __builtin_isinfl */

int __builtin_isinfl(long double ld)
{
  return __CPROVER_isinfld(ld);
}

/* FUNCTION: __builtin_isnan */

int __builtin_isnan(double d)
{
  return __CPROVER_isnand(d);
}

/* FUNCTION: __builtin_isnanf */

int __builtin_isnanf(float f)
{
  return __CPROVER_isnanf(f);
}

/* FUNCTION: __builtin_isnanl */

int __builtin_isnanl(long double ld)
{
  return __CPROVER_isnanld(ld);
}

/* FUNCTION: __builtin_huge_valf */

float __builtin_huge_valf(void)
{
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
#pragma CPROVER check disable "float-overflow"
  return 1.0f / 0.0f;
#pragma CPROVER check pop
}

/* FUNCTION: __builtin_huge_val */

double __builtin_huge_val(void)
{
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
#pragma CPROVER check disable "float-overflow"
  return 1.0 / 0.0;
#pragma CPROVER check pop
}

/* FUNCTION: __builtin_huge_vall */

long double __builtin_huge_vall(void)
{
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
#pragma CPROVER check disable "float-overflow"
  return 1.0l / 0.0l;
#pragma CPROVER check pop
}

/* FUNCTION: _dsign */

int _dsign(double d)
{
  return __CPROVER_signd(d);
}

/* FUNCTION: _ldsign */

int _ldsign(long double ld)
{
  return __CPROVER_signld(ld);
}

/* FUNCTION: _fdsign */

int _fdsign(float f)
{
  return __CPROVER_signf(f);
}

/* FUNCTION: signbit */

#undef signbit

int signbit(double d)
{
  return __CPROVER_signd(d);
}

/* FUNCTION: __signbitd */

int __signbitd(double d)
{
  return __CPROVER_signd(d);
}

/* FUNCTION: __signbitf */

int __signbitf(float f)
{
  return __CPROVER_signf(f);
}

/* FUNCTION: __signbit */

int __signbit(double ld)
{
  return __CPROVER_signld(ld);
}

/* FUNCTION: _dclass */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

short _dclass(double d)
{
__CPROVER_HIDE:
  return __CPROVER_isnand(d)?FP_NAN:
         __CPROVER_isinfd(d)?FP_INFINITE:
         d==0?FP_ZERO:
         __CPROVER_isnormald(d)?FP_NORMAL:
         FP_SUBNORMAL;
}

/* FUNCTION: _ldclass */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

short _ldclass(long double ld)
{
__CPROVER_HIDE:
  return __CPROVER_isnanld(ld)?FP_NAN:
         __CPROVER_isinfld(ld)?FP_INFINITE:
         ld==0?FP_ZERO:
         __CPROVER_isnormalld(ld)?FP_NORMAL:
         FP_SUBNORMAL;
}

/* FUNCTION: _fdclass */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

short _fdclass(float f)
{
__CPROVER_HIDE:
  return __CPROVER_isnanf(f)?FP_NAN:
         __CPROVER_isinff(f)?FP_INFINITE:
         f==0?FP_ZERO:
         __CPROVER_isnormalf(f)?FP_NORMAL:
         FP_SUBNORMAL;
}

/* FUNCTION: __fpclassifyd */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

int __fpclassifyd(double d)
{
__CPROVER_HIDE:
  return __CPROVER_fpclassify(
    FP_NAN, FP_INFINITE, FP_NORMAL, FP_SUBNORMAL, FP_ZERO, d);
}

/* FUNCTION: __fpclassifyf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

int __fpclassifyf(float f)
{
__CPROVER_HIDE:
  return __CPROVER_fpclassify(
    FP_NAN, FP_INFINITE, FP_NORMAL, FP_SUBNORMAL, FP_ZERO, f);
}

/* FUNCTION: __fpclassifyl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

int __fpclassifyl(long double f)
{
__CPROVER_HIDE:
  return __CPROVER_fpclassify(
    FP_NAN, FP_INFINITE, FP_NORMAL, FP_SUBNORMAL, FP_ZERO, f);
}

/* FUNCTION: __fpclassify */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

// The variant with long double below is needed for older Macs
// only; newer ones use __fpclassifyd.

#ifdef __APPLE__
int __fpclassify(long double d)
{
__CPROVER_HIDE:
  return __CPROVER_fpclassify(
    FP_NAN, FP_INFINITE, FP_NORMAL, FP_SUBNORMAL, FP_ZERO, d);
}
#else
int __fpclassify(double d)
{
__CPROVER_HIDE:
  return __CPROVER_fpclassify(
    FP_NAN, FP_INFINITE, FP_NORMAL, FP_SUBNORMAL, FP_ZERO, d);
}
#endif

/* FUNCTION: sin */

double __VERIFIER_nondet_double(void);

double sin(double x)
{
  // gross over-approximation
  double ret=__VERIFIER_nondet_double();

  if(__CPROVER_isinfd(x) || __CPROVER_isnand(x))
    __CPROVER_assume(__CPROVER_isnand(ret));
  else
  {
    __CPROVER_assume(ret<=1);
    __CPROVER_assume(ret>=-1);
    __CPROVER_assume(x!=0 || ret==0);
  }

  return ret;
}

/* FUNCTION: sinl */

long double __VERIFIER_nondet_long_double(void);

long double sinl(long double x)
{
  // gross over-approximation
  long double ret=__VERIFIER_nondet_long_double();

  if(__CPROVER_isinfld(x) || __CPROVER_isnanld(x))
    __CPROVER_assume(__CPROVER_isnanld(ret));
  else
  {
    __CPROVER_assume(ret<=1);
    __CPROVER_assume(ret>=-1);
    __CPROVER_assume(x!=0 || ret==0);
  }

  return ret;
}

/* FUNCTION: sinf */

float __VERIFIER_nondet_float(void);

float sinf(float x)
{
  // gross over-approximation
  float ret=__VERIFIER_nondet_float();

  if(__CPROVER_isinff(x) || __CPROVER_isnanf(x))
    __CPROVER_assume(__CPROVER_isnanf(ret));
  else
  {
    __CPROVER_assume(ret<=1);
    __CPROVER_assume(ret>=-1);
    __CPROVER_assume(x!=0 || ret==0);
  }

  return ret;
}

/* FUNCTION: cos */

double __VERIFIER_nondet_double(void);

double cos(double x)
{
  // gross over-approximation
  double ret=__VERIFIER_nondet_double();

  if(__CPROVER_isinfd(x) || __CPROVER_isnand(x))
    __CPROVER_assume(__CPROVER_isnand(ret));
  else
  {
    __CPROVER_assume(ret<=1);
    __CPROVER_assume(ret>=-1);
    __CPROVER_assume(x!=0 || ret==1);
  }

  return ret;
}

/* FUNCTION: cosl */

long double __VERIFIER_nondet_long_double(void);

long double cosl(long double x)
{
  // gross over-approximation
  long double ret=__VERIFIER_nondet_long_double();

  if(__CPROVER_isinfld(x) || __CPROVER_isnanld(x))
    __CPROVER_assume(__CPROVER_isnanld(ret));
  else
  {
    __CPROVER_assume(ret<=1);
    __CPROVER_assume(ret>=-1);
    __CPROVER_assume(x!=0 || ret==1);
  }

  return ret;
}

/* FUNCTION: cosf */

float __VERIFIER_nondet_float(void);

float cosf(float x)
{
__CPROVER_hide:;
  // gross over-approximation
  float ret=__VERIFIER_nondet_float();

  if(__CPROVER_isinff(x) || __CPROVER_isnanf(x))
    __CPROVER_assume(__CPROVER_isnanf(ret));
  else
  {
    __CPROVER_assume(ret<=1);
    __CPROVER_assume(ret>=-1);
    __CPROVER_assume(x!=0 || ret==1);
  }

  return ret;
}

/* FUNCTION: __CPROVER_nan_payload */

unsigned long long __VERIFIER_nondet_unsigned_long_long(void);

/// The number that GCC's __builtin_nan and __builtin_nans, and thereby nan
/// with a string literal argument, take as the payload from their argument
/// (real_nan in gcc/real.cc): optional white space and a sign, which is
/// ignored, followed by an octal number with a leading 0, a hexadecimal one
/// with a leading 0x or 0X, or a decimal one, which must end the string.
/// Straight-line code rather than a loop parses the first 48 characters,
/// which suffice for any number of up to 128 bits without leading zeros, so
/// that symbolic execution terminates also if the string is not constant or
/// it does not simplify (--no-simplify); the number in a longer string is
/// nondeterministic.
/// \param str: the argument
/// \param [out] hi: bits 64 to 127 of the number
/// \param [out] lo: bits 0 to 63 of the number
/// \return 0 for the empty string, which selects the canonical NaN; 1 for a
///   number; -1 for any other string, for which GCC does not evaluate the
///   call (and nan returns the canonical quiet NaN, as glibc does)
int __CPROVER_nan_payload(
  const char *str,
  unsigned long long *hi,
  unsigned long long *lo)
{
__CPROVER_hide:;
  // only this read of the string is checked, as the models did before: the
  // checks of the 48 copies of the step below would add hundreds of
  // properties to every program that uses NAN, the other reads are within
  // the bounds of a terminated string, and the arithmetic is modulo 2^128
  const char first = str[0];
#pragma CPROVER check push
#pragma CPROVER check disable "pointer"
#pragma CPROVER check disable "pointer-primitive"
#pragma CPROVER check disable "pointer-overflow"
#pragma CPROVER check disable "bounds"
#pragma CPROVER check disable "signed-overflow"
#pragma CPROVER check disable "unsigned-overflow"
#pragma CPROVER check disable "undefined-shift"
#pragma CPROVER check disable "conversion"
  *hi = 0;
  *lo = 0;
  if(first == 0)
    return 0;
  // 0 before the sign, 1 after it, 2 after a leading 0, 3 in the digits, 4
  // at the first character after the number
  int state = 0;
  unsigned base = 10;
  __CPROVER_size_t i = 0;
  unsigned long long h = 0, l = 0, l8;
  // one character; (h, l) = (h, l) * base + digit, modulo 2^128
#define __CPROVER_NAN_PAYLOAD_STEP                                             \
  if(state != 4)                                                               \
  {                                                                            \
    const char c = str[i];                                                     \
    const unsigned digit = c >= '0' && c <= '9'   ? (unsigned)(c - '0')        \
                           : c >= 'a' && c <= 'f' ? (unsigned)(c - 'a' + 10)   \
                           : c >= 'A' && c <= 'F' ? (unsigned)(c - 'A' + 10)   \
                                                  : 16u;                       \
    if(state == 0 && (c == ' ' || (c >= '\t' && c <= '\r')))                   \
    {                                                                          \
    }                                                                          \
    else if(state == 0 && (c == '-' || c == '+'))                              \
      state = 1;                                                               \
    else if(state <= 1 && c == '0')                                            \
    {                                                                          \
      state = 2;                                                               \
      base = 8;                                                                \
    }                                                                          \
    else if(state == 2 && (c == 'x' || c == 'X'))                              \
    {                                                                          \
      state = 3;                                                               \
      base = 16;                                                               \
    }                                                                          \
    else if(digit < base)                                                      \
    {                                                                          \
      state = 3;                                                               \
      if(base == 10)                                                           \
      {                                                                        \
        l8 = l << 3;                                                           \
        h = ((h << 3) | (l >> 61)) + ((h << 1) | (l >> 63));                   \
        l = l8 + (l << 1);                                                     \
        h += l < l8;                                                           \
      }                                                                        \
      else if(base == 8)                                                       \
      {                                                                        \
        h = (h << 3) | (l >> 61);                                              \
        l <<= 3;                                                               \
      }                                                                        \
      else                                                                     \
      {                                                                        \
        h = (h << 4) | (l >> 60);                                              \
        l <<= 4;                                                               \
      }                                                                        \
      l += digit;                                                              \
      h += l < digit;                                                          \
    }                                                                          \
    else                                                                       \
      state = 4;                                                               \
    if(state != 4)                                                             \
      ++i;                                                                     \
  }
#define __CPROVER_NAN_PAYLOAD_STEP4                                            \
  __CPROVER_NAN_PAYLOAD_STEP __CPROVER_NAN_PAYLOAD_STEP                        \
    __CPROVER_NAN_PAYLOAD_STEP __CPROVER_NAN_PAYLOAD_STEP
#define __CPROVER_NAN_PAYLOAD_STEP16                                           \
  __CPROVER_NAN_PAYLOAD_STEP4 __CPROVER_NAN_PAYLOAD_STEP4                      \
    __CPROVER_NAN_PAYLOAD_STEP4 __CPROVER_NAN_PAYLOAD_STEP4
  __CPROVER_NAN_PAYLOAD_STEP16
  __CPROVER_NAN_PAYLOAD_STEP16
  __CPROVER_NAN_PAYLOAD_STEP16
#undef __CPROVER_NAN_PAYLOAD_STEP16
#undef __CPROVER_NAN_PAYLOAD_STEP4
#undef __CPROVER_NAN_PAYLOAD_STEP
  if(state != 4)
  {
    // more than 48 characters: any payload, which includes the canonical one
    *hi = __VERIFIER_nondet_unsigned_long_long();
    *lo = __VERIFIER_nondet_unsigned_long_long();
    return 1;
  }
  *hi = h;
  *lo = l;
  return str[i] == 0 ? 1 : -1;
#pragma CPROVER check pop
}

/* FUNCTION: __CPROVER_gcc_nanf */

int __CPROVER_nan_payload(
  const char *str,
  unsigned long long *hi,
  unsigned long long *lo);

/// The NaN that GCC's __builtin_nanf (if \p quiet) or __builtin_nansf (if
/// not) returns for \p str (real_nan and encode_ieee_single in
/// gcc/real.cc): the payload modulo 2^23 or, for the empty string, the
/// canonical payload, with the most significant fraction bit set or cleared
/// as the encoding requires, and the second one set if no other bit is.
/// HPPA, SH-4 and legacy MIPS use mips_single_format: a NaN whose most
/// significant fraction bit is set is signalling, and the canonical payload
/// has all other fraction bits set.
float __CPROVER_gcc_nanf(const char *str, int quiet)
{
__CPROVER_hide:;
  unsigned long long hi, lo;
  int is_number = __CPROVER_nan_payload(str, &hi, &lo) == 1;
  const unsigned int quiet_bit = 1u << 22;
#ifdef __CPROVER_SIGNALLING_NAN_BIT_IS_ONE
  unsigned int sig = is_number ? (unsigned int)(lo & 0x7FFFFFu) : quiet_bit - 1;
  if(quiet)
    sig &= ~quiet_bit;
  else
    sig |= quiet_bit;
#else
  unsigned int sig = is_number ? (unsigned int)(lo & 0x7FFFFFu) : 0u;
  if(quiet)
    sig |= quiet_bit;
  else
    sig &= ~quiet_bit;
#endif
  if(sig == 0)
    sig = quiet_bit >> 1;
  union
  {
    unsigned int i;
    float f;
  } u;
  u.i = 0x7F800000u | sig;
  return u.f;
}

/* FUNCTION: __CPROVER_gcc_nan */

int __CPROVER_nan_payload(
  const char *str,
  unsigned long long *hi,
  unsigned long long *lo);

/// The NaN that GCC's __builtin_nan (if \p quiet) or __builtin_nans (if not)
/// returns for \p str, as __CPROVER_gcc_nanf, with the payload modulo 2^52
/// (encode_ieee_double in gcc/real.cc).
double __CPROVER_gcc_nan(const char *str, int quiet)
{
__CPROVER_hide:;
  unsigned long long hi, lo;
  int is_number = __CPROVER_nan_payload(str, &hi, &lo) == 1;
  const unsigned long long quiet_bit = 1ull << 51;
  const unsigned long long fraction = 0xFFFFFFFFFFFFFull;
#ifdef __CPROVER_SIGNALLING_NAN_BIT_IS_ONE
  unsigned long long sig = is_number ? lo & fraction : quiet_bit - 1;
  if(quiet)
    sig &= ~quiet_bit;
  else
    sig |= quiet_bit;
#else
  unsigned long long sig = is_number ? lo & fraction : 0ull;
  if(quiet)
    sig |= quiet_bit;
  else
    sig &= ~quiet_bit;
#endif
  if(sig == 0)
    sig = quiet_bit >> 1;
  union
  {
    unsigned long long i;
    double d;
  } u;
  u.i = 0x7FF0000000000000ull | sig;
  return u.d;
}

/* FUNCTION: __CPROVER_gcc_nanl */

#ifndef __CPROVER_LIMITS_H_INCLUDED
#  include <limits.h>
#  define __CPROVER_LIMITS_H_INCLUDED
#endif

int __CPROVER_nan_payload(
  const char *str,
  unsigned long long *hi,
  unsigned long long *lo);
double __CPROVER_gcc_nan(const char *str, int quiet);

/// The NaN that GCC's __builtin_nanl (if \p quiet) or __builtin_nansl (if
/// not) returns for \p str, as __CPROVER_gcc_nanf, in the format of CBMC's
/// long double: that of double if long double has 64 bits, and otherwise
/// one with 15 exponent bits (see long_double_type), whose payload is
/// modulo 2^112 for 128 bits (encode_ieee_quad in gcc/real.cc). For x86,
/// whose long double has another format, CBMC uses one of the latter.
long double __CPROVER_gcc_nanl(const char *str, int quiet)
{
__CPROVER_hide:;
  if(sizeof(long double) == sizeof(double))
  {
    union
    {
      double d;
      long double ld;
    } u;
    u.d = __CPROVER_gcc_nan(str, quiet);
    return u.ld;
  }

#ifdef LIBRARY_CHECK
  __extension__ typedef unsigned __int128 bitst;
#else
  typedef unsigned __CPROVER_bitvector[CHAR_BIT * sizeof(long double)] bitst;
#endif
  const int fraction_bits = CHAR_BIT * (int)sizeof(long double) - 16;
  const bitst quiet_bit = (bitst)1 << (fraction_bits - 1);
  unsigned long long hi, lo;
  int is_number = __CPROVER_nan_payload(str, &hi, &lo) == 1;
  bitst payload = ((bitst)hi << 64) | lo;
#ifdef __CPROVER_SIGNALLING_NAN_BIT_IS_ONE
  bitst sig = is_number ? payload & ((quiet_bit << 1) - 1) : quiet_bit - 1;
  if(quiet)
    sig &= ~quiet_bit;
  else
    sig |= quiet_bit;
#else
  bitst sig = is_number ? payload & ((quiet_bit << 1) - 1) : (bitst)0;
  if(quiet)
    sig |= quiet_bit;
  else
    sig &= ~quiet_bit;
#endif
  if(sig == 0)
    sig = quiet_bit >> 1;
  union
  {
    bitst i;
    long double ld;
  } u;
  u.i = ((bitst)0x7FFF << fraction_bits) | sig;
  return u.ld;
}

/* FUNCTION: __builtin_nan */

double __CPROVER_gcc_nan(const char *str, int quiet);

double __builtin_nan(const char *str)
{
__CPROVER_hide:;
  // a positive quiet NaN with the payload that str gives; GCC evaluates the
  // call at compile time
  return __CPROVER_gcc_nan(str, 1);
}

/* FUNCTION: __builtin_nanf */

float __CPROVER_gcc_nanf(const char *str, int quiet);

float __builtin_nanf(const char *str)
{
__CPROVER_hide:;
  // as __builtin_nan
  return __CPROVER_gcc_nanf(str, 1);
}

/* FUNCTION: __builtin_nanl */

long double __CPROVER_gcc_nanl(const char *str, int quiet);

long double __builtin_nanl(const char *str)
{
__CPROVER_hide:;
  // as __builtin_nan
  return __CPROVER_gcc_nanl(str, 1);
}

/* FUNCTION: __builtin_nans */

double __CPROVER_gcc_nan(const char *str, int quiet);

double __builtin_nans(const char *str)
{
__CPROVER_hide:;
  // a positive signalling NaN with the payload that str gives, as GCC
  // evaluates the call at compile time (glibc's SNAN)
  return __CPROVER_gcc_nan(str, 0);
}

/* FUNCTION: __builtin_nansf */

float __CPROVER_gcc_nanf(const char *str, int quiet);

float __builtin_nansf(const char *str)
{
__CPROVER_hide:;
  // as __builtin_nans (glibc's SNANF)
  return __CPROVER_gcc_nanf(str, 0);
}

/* FUNCTION: __builtin_nansl */

long double __CPROVER_gcc_nanl(const char *str, int quiet);

long double __builtin_nansl(const char *str)
{
__CPROVER_hide:;
  // as __builtin_nans (glibc's SNANL)
  return __CPROVER_gcc_nanl(str, 0);
}

/* ISO 9899:2011
 * The call nan("n-char-sequence") is equivalent to
 * strtod("NAN(n-char-sequence)", (char**) NULL); the call nan("") is
 * equivalent to strtod("NAN()", (char**) NULL). If tagp does not
 * point to an n-char sequence or an empty string, the call is
 * equivalent to strtod("NAN", (char**) NULL). Calls to nanf and nanl
 * are equivalent to the corresponding calls to strtof and strtold.
 *
 * The nan functions return a quiet NaN, if available, with content
 * indicated through tagp. If the implementation does not support
 * quiet NaNs, the functions return zero.
 */

/* FUNCTION: nan */

double __CPROVER_gcc_nan(const char *str, int quiet);

double nan(const char *str)
{
__CPROVER_hide:;
  // GCC evaluates calls with a string literal as it does for __builtin_nan,
  // and calls glibc's nan otherwise, which returns NAN, the canonical quiet
  // NaN, for an argument that GCC does not accept, and the same NaN as GCC
  // for most other arguments (not, e.g., for leading white space, a sign or
  // a number of more than 64 bits)
  return __CPROVER_gcc_nan(str, 1);
}

/* FUNCTION: nanf */

float __CPROVER_gcc_nanf(const char *str, int quiet);

float nanf(const char *str)
{
__CPROVER_hide:;
  // as nan
  return __CPROVER_gcc_nanf(str, 1);
}

/* FUNCTION: nanl */

long double __CPROVER_gcc_nanl(const char *str, int quiet);

long double nanl(const char *str)
{
__CPROVER_hide:;
  // as nan
  return __CPROVER_gcc_nanl(str, 1);
}

/* FUNCTION: nextUpf */

#ifndef __CPROVER_LIMITS_H_INCLUDED
#include <limits.h>
#define __CPROVER_LIMITS_H_INCLUDED
#endif


// IEEE_754 2008 althought similar to C's nextafter / nexttowards
// Loosely assumes that float is (IEEE-754) binary32

union mixf
{
  float f;
  #ifdef LIBRARY_CHECK
  int bv;
  #else
  __CPROVER_bitvector[CHAR_BIT * sizeof(float)] bv;
  #endif
};

float nextUpf(float f)
{
__CPROVER_hide:;
  // as glibc's nextupf returns, x + x for a NaN x: the NaN result that the
  // architecture gives for the NaN operand x
  if (__CPROVER_isnanf(f))
    return f + f;
  else if (f == 0.0f)
    return 0x1p-149f;
  else if (f > 0.0f)
  {
    if (__CPROVER_isinff(f))
      return f;

    union mixf m;
    m.f = f;
    ++m.bv;
    return m.f;
  }
  else
  {
    //assert(f < 0.0f);

    union mixf m;
    m.f = f;
    --m.bv;
    return m.f;
  }
}

/* FUNCTION: nextUp */

#ifndef __CPROVER_LIMITS_H_INCLUDED
#include <limits.h>
#define __CPROVER_LIMITS_H_INCLUDED
#endif


// IEEE_754 2008 althought similar to C's nextafter / nexttowards
// Loosely assumes that double is (IEEE-754) binary64

union mixd
{
  double f;
  #ifdef LIBRARY_CHECK
  long long int bv;
  #else
  __CPROVER_bitvector[CHAR_BIT * sizeof(double)] bv;
  #endif
};

double nextUp(double d)
{
__CPROVER_hide:;
  // as glibc's nextup returns, x + x for a NaN x: the NaN result that the
  // architecture gives for the NaN operand x
  if (__CPROVER_isnand(d))
    return d + d;
  else if (d == 0.0)
    return 0x1.0p-1074;
  else if (d > 0.0)
  {
    if (__CPROVER_isinfd(d))
      return d;

    union mixd m;
    m.f = d;
    ++m.bv;
    return m.f;
  }
  else
  {
    //assert(d < 0.0);

    union mixd m;
    m.f = d;
    --m.bv;
    return m.f;
  }
}


/* FUNCTION: nextUpl */

#ifndef __CPROVER_LIMITS_H_INCLUDED
#include <limits.h>
#define __CPROVER_LIMITS_H_INCLUDED
#endif

// IEEE_754 2008 althought similar to C's nextafter / nexttowards

union mixl
{
  long double f;
  #ifdef LIBRARY_CHECK
  long long int bv;
  #else
  __CPROVER_bitvector[CHAR_BIT * sizeof(long double)] bv;
  #endif
};

long double nextUpl(long double d)
{
__CPROVER_hide:;
  // as glibc's nextupl returns, x + x for a NaN x: the NaN result that the
  // architecture gives for the NaN operand x
  if(__CPROVER_isnanld(d))
    return d + d;
  else if (d == 0.0)
  {
    union mixl m;
    m.bv = 0x1;
    return m.f;
  }
  else if (d > 0.0)
  {
    if(__CPROVER_isinfld(d))
      return d;

    union mixl m;
    m.f = d;
    ++m.bv;
    return m.f;
  }
  else
  {
    //assert(d < 0.0);

    union mixl m;
    m.f = d;
    --m.bv;
    return m.f;
  }
  
}




/* FUNCTION: sqrtf */

/* IEEE 754 squareRoot, which is correctly rounded (C11 F.10.4.5). */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

float nextUpf(float f);

float __VERIFIER_nondet_float(void);

extern int __CPROVER_rounding_mode;

float sqrtf(float f)
{
__CPROVER_hide:;

  if(f < 0.0f)
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0f / 0.0f; // NaN
#pragma CPROVER check pop
  else if(__CPROVER_isnanf(f))
  {
    // the NaN result that the architecture gives for the NaN operand f, as
    // the square root instructions return
    return f + f;
  }
  else if(__CPROVER_isinff(f) || f == 0.0f) // +Inf, or +-0
  {
    return f;
  }
  else
  {
    // The square root of any positive (normal or subnormal) number is
    // normal. Pick the normal number lower such that
    // lower <= sqrt(f) < upper, where upper is the next number.
    float lower = __VERIFIER_nondet_float();
    __CPROVER_assume(lower > 0.0f);
    __CPROVER_assume(__CPROVER_isnormalf(lower));
    float upper = nextUpf(lower);

    // Compare squares exactly: fma(a, b, -f) computes a * b - f with a single
    // rounding, and rounding upward (downward) preserves whether the exact
    // result is positive (non-negative). Note that upper may be +Inf.
    const int rounding_mode = fegetround();
    const int saved_rounding_mode = __CPROVER_rounding_mode;
    __CPROVER_rounding_mode = 2; // upward
    __CPROVER_assume(__CPROVER_fmaf(lower, lower, -f) <= 0.0f);
    __CPROVER_assume(__CPROVER_fmaf(upper, upper, -f) > 0.0f);
    __CPROVER_rounding_mode = 1; // downward
    // Let lower = M * q and upper = (M + 1) * q, with q the distance between
    // them. Then f is an integer multiple of q * q. When rounding to nearest,
    // lower is the result iff f < (M + 1/2)^2 * q^2, i.e., iff
    // f <= M * (M + 1) * q^2 = lower * upper. There are no ties.
    const int lower_is_nearer = __CPROVER_fmaf(lower, upper, -f) >= 0.0f;
    // lower * lower == f (as lower * lower <= f holds)
    const int is_exact = __CPROVER_fmaf(lower, lower, -f) >= 0.0f;
    __CPROVER_rounding_mode = saved_rounding_mode;

    switch(rounding_mode)
    {
    case FE_TONEAREST:
      return lower_is_nearer ? lower : upper;
    case FE_UPWARD:
      return is_exact ? lower : upper;
    case FE_DOWNWARD: // Fall through
    case FE_TOWARDZERO:
      return lower;
    default:;
      return __VERIFIER_nondet_float();
    }
  }
}

/* FUNCTION: sqrt */

/* See sqrtf. */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

double nextUp(double f);

double __VERIFIER_nondet_double(void);

extern int __CPROVER_rounding_mode;

double sqrt(double f)
{
__CPROVER_hide:;

  if(f < 0.0)
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0 / 0.0; // NaN
#pragma CPROVER check pop
  else if(__CPROVER_isnand(f))
  {
    // the NaN result that the architecture gives for the NaN operand f, as
    // the square root instructions return
    return f + f;
  }
  else if(__CPROVER_isinfd(f) || f == 0.0) // +Inf, or +-0
  {
    return f;
  }
  else
  {
    // The square root of any positive (normal or subnormal) number is
    // normal. Pick the normal number lower such that
    // lower <= sqrt(f) < upper, where upper is the next number.
    double lower = __VERIFIER_nondet_double();
    __CPROVER_assume(lower > 0.0);
    __CPROVER_assume(__CPROVER_isnormald(lower));
    double upper = nextUp(lower);

    // Compare squares exactly: fma(a, b, -f) computes a * b - f with a single
    // rounding, and rounding upward (downward) preserves whether the exact
    // result is positive (non-negative). Note that upper may be +Inf.
    const int rounding_mode = fegetround();
    const int saved_rounding_mode = __CPROVER_rounding_mode;
    __CPROVER_rounding_mode = 2; // upward
    __CPROVER_assume(__CPROVER_fma(lower, lower, -f) <= 0.0);
    __CPROVER_assume(__CPROVER_fma(upper, upper, -f) > 0.0);
    __CPROVER_rounding_mode = 1; // downward
    // Let lower = M * q and upper = (M + 1) * q, with q the distance between
    // them. Then f is an integer multiple of q * q. When rounding to nearest,
    // lower is the result iff f < (M + 1/2)^2 * q^2, i.e., iff
    // f <= M * (M + 1) * q^2 = lower * upper. There are no ties.
    const int lower_is_nearer = __CPROVER_fma(lower, upper, -f) >= 0.0;
    // lower * lower == f (as lower * lower <= f holds)
    const int is_exact = __CPROVER_fma(lower, lower, -f) >= 0.0;
    __CPROVER_rounding_mode = saved_rounding_mode;

    switch(rounding_mode)
    {
    case FE_TONEAREST:
      return lower_is_nearer ? lower : upper;
    case FE_UPWARD:
      return is_exact ? lower : upper;
    case FE_DOWNWARD: // Fall through
    case FE_TOWARDZERO:
      return lower;
    default:;
      return __VERIFIER_nondet_double();
    }
  }
}

/* FUNCTION: sqrtl */

/* See sqrtf. */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long double nextUpl(long double f);

long double __VERIFIER_nondet_long_double(void);

extern int __CPROVER_rounding_mode;

long double sqrtl(long double f)
{
__CPROVER_hide:;

  if(f < 0.0l)
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0l / 0.0l; // NaN
#pragma CPROVER check pop
  else if(__CPROVER_isnanld(f))
  {
    // the NaN result that the architecture gives for the NaN operand f, as
    // the square root instructions return
    return f + f;
  }
  else if(__CPROVER_isinfld(f) || f == 0.0l) // +Inf, or +-0
  {
    return f;
  }
  else
  {
    // The square root of any positive (normal or subnormal) number is
    // normal. Pick the normal number lower such that
    // lower <= sqrt(f) < upper, where upper is the next number.
    long double lower = __VERIFIER_nondet_long_double();
    __CPROVER_assume(lower > 0.0l);
    __CPROVER_assume(__CPROVER_isnormalld(lower));
    long double upper = nextUpl(lower);

    // Compare squares exactly: fma(a, b, -f) computes a * b - f with a single
    // rounding, and rounding upward (downward) preserves whether the exact
    // result is positive (non-negative). Note that upper may be +Inf.
    const int rounding_mode = fegetround();
    const int saved_rounding_mode = __CPROVER_rounding_mode;
    __CPROVER_rounding_mode = 2; // upward
    __CPROVER_assume(__CPROVER_fmal(lower, lower, -f) <= 0.0l);
    __CPROVER_assume(__CPROVER_fmal(upper, upper, -f) > 0.0l);
    __CPROVER_rounding_mode = 1; // downward
    // Let lower = M * q and upper = (M + 1) * q, with q the distance between
    // them. Then f is an integer multiple of q * q. When rounding to nearest,
    // lower is the result iff f < (M + 1/2)^2 * q^2, i.e., iff
    // f <= M * (M + 1) * q^2 = lower * upper. There are no ties.
    const int lower_is_nearer = __CPROVER_fmal(lower, upper, -f) >= 0.0l;
    // lower * lower == f (as lower * lower <= f holds)
    const int is_exact = __CPROVER_fmal(lower, lower, -f) >= 0.0l;
    __CPROVER_rounding_mode = saved_rounding_mode;

    switch(rounding_mode)
    {
    case FE_TONEAREST:
      return lower_is_nearer ? lower : upper;
    case FE_UPWARD:
      return is_exact ? lower : upper;
    case FE_DOWNWARD: // Fall through
    case FE_TOWARDZERO:
      return lower;
    default:;
      return __VERIFIER_nondet_long_double();
    }
  }
}

/* ISO 9899:2011
 * The fmax functions determine the maximum numeric value of their
 * arguments. 242)
 *
 * 242) NaN arguments are treated as missing data: if one argument is
 * a NaN and the other numeric, then the fmax functions choose the
 * numeric value. See F.10.9.2.
 *
 * - If just one argument is a NaN, the fmax functions return the other
 *   argument (if both arguments are NaNs, the functions return a NaN).
 * - The returned value is exact and is independent of the current
 *   rounding direction mode.
 * - The body of the fmax function might be 374)
 *       { return (isgreaterequal(x, y) || isnan(y)) ? x : y; }
 *
 * 374) Ideally, fmax would be sensitive to the sign of zero, for
 * example fmax(-0.0, +0.0) would return +0; however, implementation
 * in software might be impractical.
 */

/* FUNCTION: fmax */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

int __issignaling(double);

// TODO : Should call a __CPROVER_function so that it can be converted to SMT-LIB
double fmax(double f, double g)
{
__CPROVER_hide:;
  // glibc's generic fmax (math/s_fmax_template.c), with which those for x86
  // (sysdeps/x86_64/fpu/s_fmax.S, whose NaN result is f + g) and AArch64
  // (the fmaxnm instruction) agree: a quiet NaN argument is ignored, and a
  // signalling one gives the NaN result of f + g
  if(f >= g)
    return f;
  else if(f < g)
    return g;
  else if(__issignaling(f) || __issignaling(g))
    return f + g;
#ifdef __CPROVER_GLIBC_FMAX_NANS_GIVE_DEFAULT_NAN
  else if(isnan(f) && isnan(g))
    return f + g; // the canonical NaN that RISC-V's fmax.d returns
#endif
  else
    return isnan(g) ? f : g;
}

/* FUNCTION: fmaxf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

int __issignalingf(float);

// TODO : Should call a __CPROVER_function so that it can be converted to SMT-LIB
float fmaxf(float f, float g)
{
__CPROVER_hide:;
  // as fmax
  if(f >= g)
    return f;
  else if(f < g)
    return g;
  else if(__issignalingf(f) || __issignalingf(g))
    return f + g;
#ifdef __CPROVER_GLIBC_FMAX_NANS_GIVE_DEFAULT_NAN
  else if(isnan(f) && isnan(g))
    return f + g; // the canonical NaN that RISC-V's fmax.s returns
#endif
  else
    return isnan(g) ? f : g;
}

/* FUNCTION: fmaxl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

int __issignalingl(long double);

// TODO : Should call a __CPROVER_function so that it can be converted to SMT-LIB
long double fmaxl(long double f, long double g)
{
__CPROVER_hide:;
  // as fmax, which glibc uses for long double also on AArch64 and RISC-V
  // (x86 uses the x87 rule for two NaNs, which CBMC does not model)
  if(f >= g)
    return f;
  else if(f < g)
    return g;
  else if(__issignalingl(f) || __issignalingl(g))
    return f + g;
  else
    return isnan(g) ? f : g;
}

/* ISO 9899:2011
 * The fmin functions determine the minimum numeric value of their
 * arguments.243)
 *
 * 243) The fmin functions are analogous to the fmax functions in
 * their treatment of NaNs.
 *
 * - The fmin functions are analogous to the fmax functions (see F.10.9.2).
 * - The returned value is exact and is independent of the current
 *   rounding direction mode.
 */

/* FUNCTION: fmin */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

int __issignaling(double);

// TODO : Should call a __CPROVER_function so that it can be converted to SMT-LIB
double fmin(double f, double g)
{
__CPROVER_hide:;
  // as fmax (math/s_fmin_template.c, sysdeps/x86_64/fpu/s_fmin.S, fminnm)
  if(f <= g)
    return f;
  else if(f > g)
    return g;
  else if(__issignaling(f) || __issignaling(g))
    return f + g;
#ifdef __CPROVER_GLIBC_FMAX_NANS_GIVE_DEFAULT_NAN
  else if(isnan(f) && isnan(g))
    return f + g; // the canonical NaN that RISC-V's fmin.d returns
#endif
  else
    return isnan(g) ? f : g;
}

/* FUNCTION: fminf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

int __issignalingf(float);

// TODO : Should call a __CPROVER_function so that it can be converted to SMT-LIB
float fminf(float f, float g)
{
__CPROVER_hide:;
  // as fmin
  if(f <= g)
    return f;
  else if(f > g)
    return g;
  else if(__issignalingf(f) || __issignalingf(g))
    return f + g;
#ifdef __CPROVER_GLIBC_FMAX_NANS_GIVE_DEFAULT_NAN
  else if(isnan(f) && isnan(g))
    return f + g; // the canonical NaN that RISC-V's fmin.s returns
#endif
  else
    return isnan(g) ? f : g;
}

/* FUNCTION: fminl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

int __issignalingl(long double);

// TODO : Should call a __CPROVER_function so that it can be converted to SMT-LIB
long double fminl(long double f, long double g)
{
__CPROVER_hide:;
  // as fmaxl
  if(f <= g)
    return f;
  else if(f > g)
    return g;
  else if(__issignalingl(f) || __issignalingl(g))
    return f + g;
  else
    return isnan(g) ? f : g;
}

/* ISO 9899:2011
 * The fdim functions determine the positive difference between their
 * arguments:
 *     x - y if x > y
 *     +0    if x <= y
 * A range error may occur.
 */

/* FUNCTION: fdim */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

// glibc's fdim returns f - g, a NaN, if f or g is a NaN
double fdim(double f, double g)
{
  return ((f <= g) ? +0.0 : f - g);
}

/* FUNCTION: fdimf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

// glibc's fdimf returns f - g, a NaN, if f or g is a NaN
float fdimf(float f, float g)
{
  return ((f <= g) ? +0.0f : f - g);
}

/* FUNCTION: fdiml */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

// glibc's fdiml returns f - g, a NaN, if f or g is a NaN
long double fdiml(long double f, long double g)
{
  return ((f <= g) ? +0.0l : f - g);
}

/* ISO 9899:2011
 *
 * The ceil functions compute the smallest integer value not less than
 * x.
 */

/* FUNCTION: ceil */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

double ceil(double x)
{
  return __CPROVER_round_to_integrald(x, 2); // FE_UPWARD
}

/* FUNCTION: ceilf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

float ceilf(float x)
{
  return __CPROVER_round_to_integralf(x, 2); // FE_UPWARD
}


/* FUNCTION: ceill */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long double ceill(long double x)
{
  return __CPROVER_round_to_integralld(x, 2); // FE_UPWARD
}


/* ISO 9899:2011
 *
 * The floor functions compute the largest integer value not greater than x.
 */

/* FUNCTION: floor */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

double floor(double x)
{
  return __CPROVER_round_to_integrald(x, 1); // FE_DOWNWARD
}

/* FUNCTION: floorf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

float floorf(float x)
{
  return __CPROVER_round_to_integralf(x, 1); // FE_DOWNWARD
}


/* FUNCTION: floorl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long double floorl(long double x)
{
  return __CPROVER_round_to_integralld(x, 1); // FE_DOWNWARD
}


/* ISO 9899:2011
 *
 * The trunc functions round their argument to the integer value, in
 * floating format, nearest to but no larger in magnitude than the argument.
 */

/* FUNCTION: trunc */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

double trunc(double x)
{
  return __CPROVER_round_to_integrald(x, 3); // FE_TOWARDZERO
}

/* FUNCTION: truncf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

float truncf(float x)
{
  return __CPROVER_round_to_integralf(x, 3); // FE_TOWARDZERO
}


/* FUNCTION: truncl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long double truncl(long double x)
{
  return __CPROVER_round_to_integralld(x, 3); // FE_TOWARDZERO
}


/* ISO 9899:2011
 *
 * The round functions round their argument to the integer value, in
 * floating format, nearest to but no larger in magnitude than the argument.
 */

/* FUNCTION: round */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

double round(double x)
{
  return __CPROVER_round_to_integrald(x, 4); // RNA
}

/* FUNCTION: roundf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

float roundf(float x)
{
  return __CPROVER_round_to_integralf(x, 4); // RNA
}


/* FUNCTION: roundl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long double roundl(long double x)
{
  return __CPROVER_round_to_integralld(x, 4); // RNA
}



/* ISO 9899:2011
 *
 * The nearbyint functions round their argument to an integer value in
 * floating-point format, using the current rounding direction and
 * without raising the inexact floating-point exception.
 */

/* FUNCTION: nearbyint */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

double nearbyint(double x)
{
  return __CPROVER_round_to_integrald(x, __CPROVER_rounding_mode);
}

/* FUNCTION: nearbyintf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

float nearbyintf(float x)
{
  return __CPROVER_round_to_integralf(x, __CPROVER_rounding_mode);
}


/* FUNCTION: nearbyintl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

long double nearbyintl(long double x)
{
  return __CPROVER_round_to_integralld(x, __CPROVER_rounding_mode);
}



/* ISO 9899:2011
 *
 * The rint functions differ from the nearbyint functions (7.12.9.3)
 * only in that the rint functions may raise the inexact
 * floating-point exception if the result differs in value from the argument.
 */

/* FUNCTION: rint */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

double rint(double x)
{
  return __CPROVER_round_to_integrald(x, __CPROVER_rounding_mode);
}

/* FUNCTION: rintf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

float rintf(float x)
{
  return __CPROVER_round_to_integralf(x, __CPROVER_rounding_mode);
}

/* FUNCTION: rintl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

long double rintl(long double x)
{
  return __CPROVER_round_to_integralld(x, __CPROVER_rounding_mode);
}



/* ISO 9899:2011
 *
 * The lrint and llrint functions round their argument to the nearest
 * integer value, rounding according to the current rounding
 * direction. If the rounded value is outside the range of the return
 * type, the numeric result is unspecified and a domain error or range
 * error may occur.
 */

/* FUNCTION: lrint */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

long int lrint(double x)
{
  double rti = __CPROVER_round_to_integrald(x, __CPROVER_rounding_mode);
  return (long int)rti;
}

/* FUNCTION: lrintf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

long int lrintf(float x)
{
  float rti = __CPROVER_round_to_integralf(x, __CPROVER_rounding_mode);
  return (long int)rti;
}


/* FUNCTION: lrintl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

long int lrintl(long double x)
{
  long double rti = __CPROVER_round_to_integralld(x, __CPROVER_rounding_mode);
  return (long int)rti;
}


/* FUNCTION: llrint */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

long long int llrint(double x)
{
  double rti = __CPROVER_round_to_integrald(x, __CPROVER_rounding_mode);
  return (long long int)rti;
}

/* FUNCTION: llrintf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

long long int llrintf(float x)
{
  float rti = __CPROVER_round_to_integralf(x, __CPROVER_rounding_mode);
  return (long long int)rti;
}


/* FUNCTION: llrintl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

extern int __CPROVER_rounding_mode;

long long int llrintl(long double x)
{
  long double rti = __CPROVER_round_to_integralld(x, __CPROVER_rounding_mode);
  return (long long int)rti;
}


/* ISO 9899:2011
 *
 * The lround and llround functions round their argument to the
 * nearest integer value, rounding halfway cases away from zero,
 * regardless of the current rounding direction. If the rounded value
 * is outside the range of the return type, the numeric result is
 * unspecified and a domain error or range error may occur.
 */

/* FUNCTION: lround */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long int lround(double x)
{
  double rti = __CPROVER_round_to_integrald(x, 4); // RNA
  return (long int)rti;
}

/* FUNCTION: lroundf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long int lroundf(float x)
{
  float rti = __CPROVER_round_to_integralf(x, 4); // RNA
  return (long int)rti;
}


/* FUNCTION: lroundl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long int lroundl(long double x)
{
  long double rti = __CPROVER_round_to_integralld(x, 4); // RNA
  return (long int)rti;
}


/* FUNCTION: llround */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long long int llround(double x)
{
  double rti = __CPROVER_round_to_integrald(x, 4); // RNA
  return (long long int)rti;
}

/* FUNCTION: llroundf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long long int llroundf(float x)
{
  float rti = __CPROVER_round_to_integralf(x, 4); // RNA
  return (long long int)rti;
}


/* FUNCTION: llroundl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long long int llroundl(long double x)
{
  long double rti = __CPROVER_round_to_integralld(x, 4); // RNA
  return (long long int)rti;
}


/* ISO 9899:2011
 *
 * The modf functions break the argument value into integral and
 * fractional parts, each of which has the same type and sign as the
 * argument. They store the integral part (in floating-point format)
 * in the object pointed to by iptr.
 */

/* FUNCTION: modf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

double modf(double x, double *iptr)
{
  *iptr = __CPROVER_round_to_integrald(x, 3); // FE_TOWARDZERO
  return (x - *iptr);
}

/* FUNCTION: modff */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

float modff(float x, float *iptr)
{
  *iptr = __CPROVER_round_to_integralf(x, 3); // FE_TOWARDZERO
  return (x - *iptr);
}


/* FUNCTION: modfl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long double modfl(long double x, long double *iptr)
{
  *iptr = __CPROVER_round_to_integralld(x, 3); // FE_TOWARDZERO
  return (x - *iptr);
}



/* FUNCTION: __sort_of_CPROVER_remainder */
// TODO : Should be a real __CPROVER function to convert to SMT-LIB

double __sort_of_CPROVER_remainder (int rounding_mode, double x, double y)
{
  // glibc's remainder computes a NaN result as x * fabs(y)
  // (sysdeps/ieee754/dbl-64/e_remainder.c), except that it gives the
  // NaN the sign of a NaN x if y is finite, which only differs on
  // architectures that do not propagate the sign of a NaN operand
  if(__CPROVER_isnand(x) || __CPROVER_isnand(y))
    return x * __CPROVER_fabs(y);
  else if(x == 0.0 || __CPROVER_isinfd(y))
    return x;

  // Extended precision helps... a bit...
  long double div = x/y;
  long double n = __CPROVER_round_to_integrald(rounding_mode, div);
  long double res = (-y * n) + x;   // TODO : FMA would be an improvement
  return res;
}

/* FUNCTION: __sort_of_CPROVER_remainderf */
// TODO : Should be a real __CPROVER function to convert to SMT-LIB

float __sort_of_CPROVER_remainderf (int rounding_mode, float x, float y)
{
  // glibc's remainderf computes a NaN result as x * fabsf(y)
  // (sysdeps/ieee754/flt-32/e_remainderf.c), except that it gives the
  // NaN the sign of a NaN x if y is finite, which only differs on
  // architectures that do not propagate the sign of a NaN operand
  if(__CPROVER_isnanf(x) || __CPROVER_isnanf(y))
    return x * __CPROVER_fabsf(y);
  else if(x == 0.0f || __CPROVER_isinff(y))
    return x;

  // Extended precision helps... a bit...
  long double div = x/y;
  long double n = __CPROVER_round_to_integralf(rounding_mode, div);
  long double res = (-y * n) + x;   // TODO : FMA would be an improvement
  return res;
}

/* FUNCTION: __sort_of_CPROVER_remainderl */
// TODO : Should be a real __CPROVER function to convert to SMT-LIB

long double __sort_of_CPROVER_remainderl (int rounding_mode, long double x, long double y)
{
  // glibc's remainderl computes a NaN result for a binary128 long double as
  // (x * y) / (x * y) (see sysdeps/ieee754/ldbl-128/e_remainderl.c)
  if(__CPROVER_isnanld(x) || __CPROVER_isnanld(y))
    return x * y;
  else if(x == 0.0 || __CPROVER_isinfld(y))
    return x;

  // Extended precision helps... a bit...
  long double div = x/y;
  long double n = __CPROVER_round_to_integralld(rounding_mode, div);
  long double res = (-y * n) + x;   // TODO : FMA would be an improvement
  return res;
}



/* ISO 9899:2011
 *
 * The fmod functions return the value x - ny, for some
 * integer n such that, if y is nonzero, the result has the same sign
 * as x and magnitude less than the magnitude of y. If y is zero,
 * whether a domain error occurs or the fmod functions return zero is
 * implementation-defined.
 */

/* FUNCTION: fmod */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

double fmod(double x, double y)
{
  return __CPROVER_fmod(x, y);
}

/* FUNCTION: fmodf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

float fmodf(float x, float y)
{
  return __CPROVER_fmodf(x, y);
}

/* FUNCTION: fmodl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long double fmodl(long double x, long double y)
{
  return __CPROVER_fmodl(x, y);
}

/* ISO 9899:2011
 *
 * The remainder functions compute the remainder x REM y required by
 * IEC 60559.239)
 *
 * 239) "When y != 0, the remainder r = x REM y is defined regardless
 *      of the rounding mode by the  mathematical relation r = x - n
 *      y, where n is the integer nearest the exact value of x/y;
 *      whenever | n -  x/y | = 1/2, then n is even. If r = 0, its
 *      sign shall be that of x." This definition is applicable for
 *      all implementations.
 */

/* FUNCTION: remainder */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

double __sort_of_CPROVER_remainder (int rounding_mode, double x, double y);

double remainder(double x, double y) { return __sort_of_CPROVER_remainder(FE_TONEAREST, x, y); }


/* FUNCTION: remainderf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

float __sort_of_CPROVER_remainderf (int rounding_mode, float x, float y);

float remainderf(float x, float y) { return __sort_of_CPROVER_remainderf(FE_TONEAREST, x, y); }


/* FUNCTION: remainderl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#include <fenv.h>
#define __CPROVER_FENV_H_INCLUDED
#endif

long double __sort_of_CPROVER_remainderl (int rounding_mode, long double x, long double y);

long double remainderl(long double x, long double y) { return __sort_of_CPROVER_remainderl(FE_TONEAREST, x, y); }




/* ISO 9899:2011
 * The copysign functions produce a value with the magnitude of x and
 * the sign of y. They produce a NaN (with the sign of y) if x is a
 * NaN. On implementations that represent a signed zero but do not
 * treat negative zero consistently in arithmetic operations, the
 * copysign functions regard the sign of zero as positive.
 */

/* FUNCTION: copysign */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

double fabs (double d);

double copysign(double x, double y)
{
  double abs = fabs(x);
  return (signbit(y)) ? -abs : abs;
}

/* FUNCTION: copysignf */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

float fabsf (float d);

float copysignf(float x, float y)
{
  float abs = fabsf(x);
  return (signbit(y)) ? -abs : abs;
}

/* FUNCTION: copysignl */

#ifndef __CPROVER_MATH_H_INCLUDED
#include <math.h>
#define __CPROVER_MATH_H_INCLUDED
#endif

long double fabsl (long double d);

long double copysignl(long double x, long double y)
{
  long double abs = fabsl(x);
  return (signbit(y)) ? -abs : abs;
}

/* FUNCTION: exp2 */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

double exp2(double x)
{
  return pow(2.0, x);
}

/* FUNCTION: exp2f */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

float exp2f(float x)
{
  return powf(2.0f, x);
}

/* FUNCTION: exp2l */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

long double exp2l(long double x)
{
  return powl(2.0l, x);
}

/* FUNCTION: exp */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

double exp(double x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnand(x))
    return x + x;
  else if(__CPROVER_isinfd(x) && !__CPROVER_signd(x))
    return x;
  else if(__CPROVER_isinfd(x) && __CPROVER_signd(x))
    return +0.0;
  // underflow/overflow when the result is not representable in 11 exponent bits
  else if(x < -1024.0 * M_LN2)
  {
    errno = ERANGE;
    return 0.0;
  }
  else if(x > 1024.0 * M_LN2)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return HUGE_VAL;
#pragma CPROVER check pop
  }

  // Nicol N. Schraudolph: A Fast, Compact Approximation of the Exponential
  // Function. Neural Computation 11(4), 1999
  // https://schraudolph.org/pubs/Schraudolph99.pdf
  // 20 is 32 - 1 sign bit - 11 exponent bits
  int32_t bias = (1 << 20) * ((1 << 10) - 1);
  int32_t exp_a_x = (int32_t)(x / M_LN2 * (double)(1 << 20)) + bias;
  // EXP'C controls the approximation; the paper suggests 60801, but -1 yields
  // an upper bound and 90253 a lower bound, and we pick a value in between.
  int32_t lower = exp_a_x - 90253;
  int32_t upper = exp_a_x + 1;
  int32_t result = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(result >= lower);
  __CPROVER_assume(result <= upper);

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(double) == 2 * sizeof(int32_t),
     "bit width of double is 2x bit width of int32_t");
  union U
  {
    double d;
    int32_t i[2];
  };
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  union U u = {.i = {0, result}};
#else
  union U u = {.i = {result, 0}};
#endif
  return u.d;
}

/* FUNCTION: expf */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

float expf(float x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnanf(x))
    return x + x;
  else if(__CPROVER_isinff(x) && !__CPROVER_signf(x))
    return x;
  else if(__CPROVER_isinff(x) && __CPROVER_signf(x))
    return +0.0f;
  // underflow/overflow when the result is not representable in 8 exponent bits
  else if(x < -128.0f * (float)M_LN2)
  {
    errno = ERANGE;
    return 0.0f;
  }
  else if(x > 128.0f * (float)M_LN2)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return HUGE_VALF;
#pragma CPROVER check pop
  }

  // 23 is 32 - 1 sign bit - 8 exponent bits
  int32_t bias = (1 << 23) * ((1 << 7) - 1);
  int32_t exp_a_x = (int32_t)(x / (float)M_LN2 * (float)(1 << 23)) + bias;
  // 722019 is 2^23 * [1 - [ln(ln(2)) + 1] / ln(2)] rounded up -- see Appendix
  // of Schraudolph's paper
  int32_t lower = exp_a_x - 722019;
  int32_t upper = exp_a_x + 1;
  int32_t result = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(result >= lower);
  __CPROVER_assume(result <= upper);

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(float) == sizeof(int32_t),
     "bit width of float and int32_t should match");
  union U
  {
    float f;
    int32_t i;
  };
  union U u = {.i = result};
  return u.f;
}

/* FUNCTION: expl */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FLOAT_H_INCLUDED
#  include <float.h>
#  define __CPROVER_FLOAT_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

long double expl(long double x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnanld(x))
    return x + x;
  else if(__CPROVER_isinfld(x) && !__CPROVER_signld(x))
    return x;
  else if(__CPROVER_isinfld(x) && __CPROVER_signld(x))
    return +0.0l;

#if LDBL_MAX_EXP == DBL_MAX_EXP
  return exp(x);
#else
  // underflow/overflow when the result is not representable in 15 exponent bits
  if(x < -16384.0l * M_LN2)
  {
    errno = ERANGE;
    return 0.0l;
  }
  else if(x > 16384.0l * M_LN2)
  {
    errno = ERANGE;
#  pragma CPROVER check push
#  pragma CPROVER check disable "float-overflow"
    return HUGE_VALL;
#  pragma CPROVER check pop
  }
  // 16 is 32 - 1 sign bit - 15 exponent bits
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_a_x = (int32_t)(x / M_LN2 * (long double)(1 << 16)) + bias;
  // 5641 is 2^16 * [1 - [ln(ln(2)) + 1] / ln(2)] rounded up -- see Appendix
  // of Schraudolph's paper
  int32_t lower = exp_a_x - 5641;
  int32_t upper = exp_a_x + 1;
  int32_t result = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(result >= lower);
  __CPROVER_assume(result <= upper);

#  ifndef _MSC_VER
  _Static_assert
#  else
  static_assert
#  endif
    (sizeof(long double) % sizeof(int32_t) == 0,
     "bit width of long double is a multiple of bit width of int32_t");
  union
  {
    long double l;
    int32_t i[sizeof(long double) / sizeof(int32_t)];
  } u = {.i = {0}};
#  if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  u.i[sizeof(long double) / sizeof(int32_t) - 1] = result;
#  else
  u.i[0] = result;
#  endif
  return u.l;
#endif
}

/* FUNCTION: log */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

double log(double x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnand(x))
    return x + x;
  else if(__CPROVER_isinfd(x) && !__CPROVER_signd(x))
    return x;
  else if(x == 1.0)
    return +0.0;
  else if(fpclassify(x) == FP_ZERO)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -HUGE_VAL;
#pragma CPROVER check pop
  }
  else if(__CPROVER_signd(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0 / 0.0;
#pragma CPROVER check pop
  }

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(double) == 2 * sizeof(int32_t),
     "bit width of double is 2x bit width of int32_t");
  // https://martin.ankerl.com/2007/10/04/optimized-pow-approximation-for-java-and-c-c/
  union
  {
    double d;
    int32_t i[2];
  } u = {x};
  int32_t bias = (1 << 20) * ((1 << 10) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -90253 && exp_c <= 1);
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  return ((double)u.i[1] - (double)(bias + exp_c)) * M_LN2 / (double)(1 << 20);
#else
  return ((double)u.i[0] - (double)(bias + exp_c)) * M_LN2 / (double)(1 << 20);
#endif
}

/* FUNCTION: logf */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

float logf(float x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnanf(x))
    return x + x;
  else if(__CPROVER_isinff(x) && !__CPROVER_signf(x))
    return x;
  else if(x == 1.0f)
    return +0.0f;
  else if(fpclassify(x) == FP_ZERO)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -HUGE_VALF;
#pragma CPROVER check pop
  }
  else if(__CPROVER_signf(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0f / 0.0f;
#pragma CPROVER check pop
  }

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(float) == sizeof(int32_t),
     "bit width of float and int32_t should match");
  // https://martin.ankerl.com/2007/10/04/optimized-pow-approximation-for-java-and-c-c/
  union
  {
    float f;
    int32_t i;
  } u = {x};
  int32_t bias = (1 << 23) * ((1 << 7) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -722019 && exp_c <= 1);
  return ((float)u.i - (float)(bias + exp_c)) * (float)M_LN2 / (float)(1 << 23);
}

/* FUNCTION: logl */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

#ifndef __CPROVER_FLOAT_H_INCLUDED
#  include <float.h>
#  define __CPROVER_FLOAT_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

long double logl(long double x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnanld(x))
    return x + x;
  else if(__CPROVER_isinfld(x) && !__CPROVER_signld(x))
    return x;
  else if(x == 1.0l)
    return +0.0l;
  else if(fpclassify(x) == FP_ZERO)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -HUGE_VALL;
#pragma CPROVER check pop
  }
  else if(__CPROVER_signld(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0l / 0.0l;
#pragma CPROVER check pop
  }

#if LDBL_MAX_EXP == DBL_MAX_EXP
  return log(x);
#else
#  ifndef _MSC_VER
  _Static_assert
#  else
  static_assert
#  endif
    (sizeof(long double) % sizeof(int32_t) == 0,
     "bit width of long double is a multiple of bit width of int32_t");
  union
  {
    long double l;
    int32_t i[sizeof(long double) / sizeof(int32_t)];
  } u = {x};
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -5641 && exp_c <= 1);
#  if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  return ((long double)u.i[sizeof(long double) / sizeof(int32_t) - 1] -
          (long double)(bias + exp_c)) *
         M_LN2 / (long double)(1 << 16);
#  else
  return ((long double)u.i[0] - (long double)(bias + exp_c)) * M_LN2 /
         (long double)(1 << 16);
#  endif
#endif
}

/* FUNCTION: log2 */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

double log2(double x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnand(x))
    return x + x;
  else if(__CPROVER_isinfd(x) && !__CPROVER_signd(x))
    return x;
  else if(x == 1.0)
    return +0.0;
  else if(fpclassify(x) == FP_ZERO)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -HUGE_VAL;
#pragma CPROVER check pop
  }
  else if(__CPROVER_signd(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0 / 0.0;
#pragma CPROVER check pop
  }

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(double) == 2 * sizeof(int32_t),
     "bit width of double is 2x bit width of int32_t");
  union
  {
    double d;
    int32_t i[2];
  } u = {x};
  int32_t bias = (1 << 20) * ((1 << 10) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -90253 && exp_c <= 1);
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  return ((double)u.i[1] - (double)(bias + exp_c)) / (double)(1 << 20);
#else
  return ((double)u.i[0] - (double)(bias + exp_c)) / (double)(1 << 20);
#endif
}

/* FUNCTION: log2f */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

float log2f(float x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnanf(x))
    return x + x;
  else if(__CPROVER_isinff(x) && !__CPROVER_signf(x))
    return x;
  else if(x == 1.0f)
    return +0.0f;
  else if(fpclassify(x) == FP_ZERO)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -HUGE_VALF;
#pragma CPROVER check pop
  }
  else if(__CPROVER_signf(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0f / 0.0f;
#pragma CPROVER check pop
  }

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(float) == sizeof(int32_t),
     "bit width of float and int32_t should match");
  union
  {
    float f;
    int32_t i;
  } u = {x};
  int32_t bias = (1 << 23) * ((1 << 7) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -722019 && exp_c <= 1);
  return ((float)u.i - (float)(bias + exp_c)) / (float)(1 << 23);
}

/* FUNCTION: log2l */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

#ifndef __CPROVER_FLOAT_H_INCLUDED
#  include <float.h>
#  define __CPROVER_FLOAT_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

long double log2l(long double x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnanld(x))
    return x + x;
  else if(__CPROVER_isinfld(x) && !__CPROVER_signld(x))
    return x;
  else if(x == 1.0l)
    return +0.0l;
  else if(fpclassify(x) == FP_ZERO)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -HUGE_VALL;
#pragma CPROVER check pop
  }
  else if(__CPROVER_signld(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0l / 0.0l;
#pragma CPROVER check pop
  }

#if LDBL_MAX_EXP == DBL_MAX_EXP
  return log2(x);
#else
#  ifndef _MSC_VER
  _Static_assert
#  else
  static_assert
#  endif
    (sizeof(long double) % sizeof(int32_t) == 0,
     "bit width of long double is a multiple of bit width of int32_t");
  union
  {
    long double l;
    int32_t i[sizeof(long double) / sizeof(int32_t)];
  } u = {x};
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -5641 && exp_c <= 1);
#  if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  return ((long double)u.i[sizeof(long double) / sizeof(int32_t) - 1] -
          (long double)(bias + exp_c)) /
         (long double)(1 << 16);
#  else
  return ((long double)u.i[0] - (long double)(bias + exp_c)) /
         (long double)(1 << 16);
#  endif
#endif
}

/* FUNCTION: log10 */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

double log10(double x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnand(x))
    return x + x;
  else if(__CPROVER_isinfd(x) && !__CPROVER_signd(x))
    return x;
  else if(x == 1.0)
    return +0.0;
  else if(fpclassify(x) == FP_ZERO)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -HUGE_VAL;
#pragma CPROVER check pop
  }
  else if(__CPROVER_signd(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0 / 0.0;
#pragma CPROVER check pop
  }

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(double) == 2 * sizeof(int32_t),
     "bit width of double is 2x bit width of int32_t");
  // https://martin.ankerl.com/2007/10/04/optimized-pow-approximation-for-java-and-c-c/
  union
  {
    double d;
    int32_t i[2];
  } u = {x};
  int32_t bias = (1 << 20) * ((1 << 10) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -90253 && exp_c <= 1);
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  return ((double)u.i[1] - (double)(bias + exp_c)) * (M_LN2 / M_LN10) /
         (double)(1 << 20);
#else
  return ((double)u.i[0] - (double)(bias + exp_c)) * (M_LN2 / M_LN10) /
         (double)(1 << 20);
#endif
}

/* FUNCTION: log10f */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

float log10f(float x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnanf(x))
    return x + x;
  else if(__CPROVER_isinff(x) && !__CPROVER_signf(x))
    return x;
  else if(x == 1.0f)
    return +0.0f;
  else if(fpclassify(x) == FP_ZERO)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -HUGE_VALF;
#pragma CPROVER check pop
  }
  else if(__CPROVER_signf(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0f / 0.0f;
#pragma CPROVER check pop
  }

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(float) == sizeof(int32_t),
     "bit width of float and int32_t should match");
  // https://martin.ankerl.com/2007/10/04/optimized-pow-approximation-for-java-and-c-c/
  union
  {
    float f;
    int32_t i;
  } u = {x};
  int32_t bias = (1 << 23) * ((1 << 7) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -722019 && exp_c <= 1);
  return ((float)u.i - (float)(bias + exp_c)) * (float)(M_LN2 / M_LN10) /
         (float)(1 << 23);
}

/* FUNCTION: log10l */

#ifndef __CPROVER_MATH_H_INCLUDED
#  ifdef _WIN32
#    define _USE_MATH_DEFINES
#  endif
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

#ifndef __CPROVER_FLOAT_H_INCLUDED
#  include <float.h>
#  define __CPROVER_FLOAT_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

long double log10l(long double x)
{
  // the NaN result that the architecture gives for the NaN operand x, as
  // glibc returns, e.g., x + x
  if(__CPROVER_isnanld(x))
    return x + x;
  else if(__CPROVER_isinfld(x) && !__CPROVER_signld(x))
    return x;
  else if(x == 1.0l)
    return +0.0l;
  else if(fpclassify(x) == FP_ZERO)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -HUGE_VALL;
#pragma CPROVER check pop
  }
  else if(__CPROVER_signld(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0l / 0.0l;
#pragma CPROVER check pop
  }

#if LDBL_MAX_EXP == DBL_MAX_EXP
  return log10(x);
#else
#  ifndef _MSC_VER
  _Static_assert
#  else
  static_assert
#  endif
    (sizeof(long double) % sizeof(int32_t) == 0,
     "bit width of long double is a multiple of bit width of int32_t");
  union
  {
    long double l;
    int32_t i[sizeof(long double) / sizeof(int32_t)];
  } u = {x};
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -5641 && exp_c <= 1);
#  if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  return ((long double)u.i[sizeof(long double) / sizeof(int32_t) - 1] -
          (long double)(bias + exp_c)) *
         (M_LN2 / M_LN10) / (long double)(1 << 16);
#  else
  return ((long double)u.i[0] - (long double)(bias + exp_c)) *
         (M_LN2 / M_LN10) / (long double)(1 << 16);
#  endif
#endif
}

/* FUNCTION: pow */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

double __builtin_inf(void);

int __issignaling(double);

double pow(double x, double y)
{
  // see man pow (https://linux.die.net/man/3/pow)
  if(
    __CPROVER_isfinited(x) && __CPROVER_signd(x) && __CPROVER_isfinited(y) &&
    nearbyint(y) != y)
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0 / 0.0;
#pragma CPROVER check pop
  }
  else if(x == 1.0)
  {
    // 1 also for a quiet NaN y, but glibc (sysdeps/ieee754/dbl-64/e_pow.c)
    // returns x + y for a signalling one
    return __issignaling(y) ? x + y : 1.0;
  }
  else if(fpclassify(y) == FP_ZERO)
  {
    // as for x == 1
    return __issignaling(x) ? x + y : 1.0;
  }
  else if(isnan(x) || isnan(y))
  {
    // NaN results as glibc computes them (sysdeps/ieee754/dbl-64/e_pow.c):
    // x + y if y is a NaN or infinite, and otherwise x * x, negated if x is
    // negative and y an odd integer, and inverted if y is negative. (y is
    // odd if y / 2 is not an integer; __CPROVER_fmod is not exact.) GCC
    // compiles x + y as y + x for AArch64, which matters for two NaNs.
    if(isnan(y) || isinf(y))
#ifdef __CPROVER_GLIBC_POW_NAN_IS_Y_PLUS_X
      return y + x;
#else
      return x + y;
#endif
    double x2 = x * x;
    if(__CPROVER_signd(x) && nearbyint(y) == y && nearbyint(y / 2) != y / 2)
      x2 = -x2;
    return __CPROVER_signd(y) ? 1.0 / x2 : x2;
  }
  else if(fpclassify(x) == FP_ZERO && !__CPROVER_signd(y))
  {
    if(nearbyint(y) == y && fabs(fmod(y, 2.0)) == 1.0)
      return x;
    else
      return +0.0;
  }
  else if(isinf(y))
  {
    // x == 1.0 and y-is-zero caught above
    if(x == -1.0)
      return 1.0;
    else if(__CPROVER_signd(y))
    {
      if(fabs(x) < 1.0)
        return __builtin_inf();
      else
        return +0.0;
    }
    else
    {
      if(fabs(x) < 1.0)
        return +0.0;
      else
        return __builtin_inf();
    }
  }
  else if(isinf(x) && __CPROVER_signd(x))
  {
    if(__CPROVER_signd(y))
    {
      if(nearbyint(y) == y && fabs(fmod(y, 2.0)) == 1.0)
        return -0.0;
      else
        return +0.0;
    }
    else
    {
      if(nearbyint(y) == y && fabs(fmod(y, 2.0)) == 1.0)
        return -__builtin_inf();
      else
        return __builtin_inf();
    }
  }
  else if(isinf(x) && !__CPROVER_signd(x))
  {
    if(__CPROVER_signd(y))
      return +0.0;
    else
      return __builtin_inf();
  }
  else if(fpclassify(x) == FP_ZERO && __CPROVER_signd(y))
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    if(__CPROVER_signd(x) && nearbyint(y) == y && fabs(fmod(y, 2.0)) == 1.0)
      return -HUGE_VAL;
    else
      return HUGE_VAL;
#pragma CPROVER check pop
  }

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(double) == 2 * sizeof(int32_t),
     "bit width of double is 2x bit width of int32_t");
  // https://martin.ankerl.com/2007/10/04/optimized-pow-approximation-for-java-and-c-c/
  union
  {
    double d;
    int32_t i[2];
  } u = {x};
  int32_t bias = (1 << 20) * ((1 << 10) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -90253 && exp_c <= 1);
#pragma CPROVER check push
#pragma CPROVER check disable "signed-overflow"
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  double mult_result = y * (double)(u.i[1] - (bias + exp_c));
#else
  double mult_result = y * (double)(u.i[0] - (bias + exp_c));
#endif
#pragma CPROVER check pop
  if(fabs(mult_result) > (double)(1 << 30))
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return y > 0.0 ? HUGE_VAL : 0.0;
#pragma CPROVER check pop
  }
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  u.i[1] = (int32_t)mult_result + (bias + exp_c);
  u.i[0] = 0;
#else
  u.i[0] = (int32_t)mult_result + (bias + exp_c);
  u.i[1] = 0;
#endif
  return u.d;
}

/* FUNCTION: powf */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

float __builtin_inff(void);

int __issignalingf(float);

float powf(float x, float y)
{
  // see man pow (https://linux.die.net/man/3/pow)
  if(
    __CPROVER_isfinitef(x) && __CPROVER_signf(x) && __CPROVER_isfinitef(y) &&
    nearbyintf(y) != y)
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0f / 0.0f;
#pragma CPROVER check pop
  }
  else if(x == 1.0f)
  {
    // as for pow (sysdeps/ieee754/flt-32/e_powf.c)
    return __issignalingf(y) ? x + y : 1.0f;
  }
  else if(fpclassify(y) == FP_ZERO)
    return __issignalingf(x) ? x + y : 1.0f;
  else if(isnanf(x) || isnanf(y))
  {
    // NaN results as glibc computes them (sysdeps/ieee754/flt-32/e_powf.c):
    // x + y if y is a NaN or infinite, and otherwise x * x, negated if x is
    // negative and y an odd integer, and inverted if y is negative. (y is
    // odd if y / 2 is not an integer; __CPROVER_fmodf is not exact.)
    if(isnanf(y) || isinff(y))
      return x + y;
    float x2 = x * x;
    if(__CPROVER_signf(x) && nearbyintf(y) == y && nearbyintf(y / 2) != y / 2)
    {
      x2 = -x2;
    }
    return __CPROVER_signf(y) ? 1.0f / x2 : x2;
  }
  else if(fpclassify(x) == FP_ZERO && !__CPROVER_signf(y))
  {
    if(nearbyintf(y) == y && fabsf(fmodf(y, 2.0f)) == 1.0f)
      return x;
    else
      return +0.0f;
  }
  else if(isinff(y))
  {
    // x == 1.0f and y-is-zero caught above
    if(x == -1.0f)
      return 1.0f;
    else if(__CPROVER_signf(y))
    {
      if(fabsf(x) < 1.0f)
        return __builtin_inff();
      else
        return +0.0f;
    }
    else
    {
      if(fabsf(x) < 1.0f)
        return +0.0f;
      else
        return __builtin_inff();
    }
  }
  else if(isinff(x) && __CPROVER_signf(x))
  {
    if(__CPROVER_signf(y))
    {
      if(nearbyintf(y) == y && fabsf(fmodf(y, 2.0f)) == 1.0f)
        return -0.0f;
      else
        return +0.0f;
    }
    else
    {
      if(nearbyintf(y) == y && fabsf(fmodf(y, 2.0f)) == 1.0f)
        return -__builtin_inff();
      else
        return __builtin_inff();
    }
  }
  else if(isinff(x) && !__CPROVER_signf(x))
  {
    if(__CPROVER_signf(y))
      return +0.0f;
    else
      return __builtin_inff();
  }
  else if(fpclassify(x) == FP_ZERO && __CPROVER_signf(y))
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    if(
      __CPROVER_signf(x) && nearbyintf(y) == y && fabsf(fmodf(y, 2.0f)) == 1.0f)
    {
      return -HUGE_VALF;
    }
    else
      return HUGE_VALF;
#pragma CPROVER check pop
  }

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(float) == sizeof(int32_t),
     "bit width of float and int32_t should match");
  union
  {
    float f;
    int32_t i;
  } u = {x};
  int32_t bias = (1 << 23) * ((1 << 7) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -722019 && exp_c <= 1);
#pragma CPROVER check push
#pragma CPROVER check disable "signed-overflow"
  float mult_result = y * (float)(u.i - (bias + exp_c));
#pragma CPROVER check pop
  if(fabsf(mult_result) > (float)(1 << 30))
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return y > 0.0f ? HUGE_VALF : 0.0f;
#pragma CPROVER check pop
  }
  u.i = (int32_t)mult_result + (bias + exp_c);
  return u.f;
}

/* FUNCTION: powl */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FLOAT_H_INCLUDED
#  include <float.h>
#  define __CPROVER_FLOAT_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

long double __builtin_infl(void);

int __issignalingl(long double);

long double powl(long double x, long double y)
{
  // see man pow (https://linux.die.net/man/3/pow)
  if(
    __CPROVER_isfiniteld(x) && __CPROVER_signld(x) && __CPROVER_isfiniteld(y) &&
    nearbyintl(y) != y)
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return 0.0l / 0.0l;
#pragma CPROVER check pop
  }
  else if(x == 1.0l)
  {
    // as for pow (sysdeps/ieee754/ldbl-128/e_powl.c)
    return __issignalingl(y) ? x + y : 1.0l;
  }
  else if(fpclassify(y) == FP_ZERO)
    return __issignalingl(x) ? x + y : 1.0l;
  else if(isnanl(x) || isnanl(y))
  {
    // as glibc computes NaN results for a binary128 long double
    // (sysdeps/ieee754/ldbl-128/e_powl.c)
    return x + y;
  }
  else if(fpclassify(x) == FP_ZERO && !__CPROVER_signld(y))
  {
    if(nearbyintl(y) == y && fabsl(fmodl(y, 2.0l)) == 1.0l)
      return x;
    else
      return +0.0l;
  }
  else if(isinfl(y))
  {
    // x == 1.0l and y-is-zero caught above
    if(x == -1.0l)
      return 1.0l;
    else if(__CPROVER_signld(y))
    {
      if(fabsl(x) < 1.0l)
        return __builtin_infl();
      else
        return +0.0l;
    }
    else
    {
      if(fabsl(x) < 1.0l)
        return +0.0l;
      else
        return __builtin_infl();
    }
  }
  else if(isinfl(x) && __CPROVER_signld(x))
  {
    if(__CPROVER_signld(y))
    {
      if(nearbyintl(y) == y && fabsl(fmodl(y, 2.0l)) == 1.0l)
        return -0.0l;
      else
        return +0.0l;
    }
    else
    {
      if(nearbyintl(y) == y && fabsl(fmodl(y, 2.0l)) == 1.0l)
        return -__builtin_infl();
      else
        return __builtin_infl();
    }
  }
  else if(isinfl(x) && !__CPROVER_signld(x))
  {
    if(__CPROVER_signld(y))
      return +0.0f;
    else
      return __builtin_infl();
  }
  else if(fpclassify(x) == FP_ZERO && __CPROVER_signld(y))
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    if(
      __CPROVER_signld(x) && nearbyintl(y) == y &&
      fabsl(fmodl(y, 2.0l)) == 1.0l)
    {
      return -HUGE_VALL;
    }
    else
      return HUGE_VALL;
#pragma CPROVER check pop
  }

#if LDBL_MAX_EXP == DBL_MAX_EXP
  return pow(x, y);
#else
#  ifndef _MSC_VER
  _Static_assert
#  else
  static_assert
#  endif
    (sizeof(long double) % sizeof(int32_t) == 0,
     "bit width of long double is a multiple of bit width of int32_t");
  union U
  {
    long double l;
    int32_t i[sizeof(long double) / sizeof(int32_t)];
  } u = {x};
#  if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  int32_t exponent = u.i[sizeof(long double) / sizeof(int32_t) - 1];
#  else
  int32_t exponent = u.i[0];
#  endif
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -5641 && exp_c <= 1);
#  pragma CPROVER check push
#  pragma CPROVER check disable "signed-overflow"
  long double mult_result = y * (long double)(exponent - (bias + exp_c));
#  pragma CPROVER check pop
  if(fabsl(mult_result) > (long double)(1 << 30))
  {
    errno = ERANGE;
#  pragma CPROVER check push
#  pragma CPROVER check disable "float-overflow"
    return y > 0.0l ? HUGE_VALL : 0.0l;
#  pragma CPROVER check pop
  }
  int32_t result = (int32_t)mult_result + (bias + exp_c);
  union U result_u = {.i = {0}};
#  if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  result_u.i[sizeof(long double) / sizeof(int32_t) - 1] = result;
#  else
  result_u.i[0] = result;
#  endif
  return result_u.l;
#endif
}

/* FUNCTION: fma */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#  include <fenv.h>
#  define __CPROVER_FENV_H_INCLUDED
#endif

double fma(double x, double y, double z)
{
  // IEEE 754: raise FE_INVALID for 0*inf or inf+(-inf)
  if(
    (isinf(x) || isinf(y)) &&
    (fpclassify(x) == FP_ZERO || fpclassify(y) == FP_ZERO))
  {
    feraiseexcept(FE_INVALID);
  }
  else if(isinf(z)) // this is an over-approximation
  {
    feraiseexcept(FE_INVALID);
  }

  return __CPROVER_fma(x, y, z);
}

/* FUNCTION: fmaf */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#  include <fenv.h>
#  define __CPROVER_FENV_H_INCLUDED
#endif

float fmaf(float x, float y, float z)
{
  if(
    (isinff(x) || isinff(y)) &&
    (fpclassify(x) == FP_ZERO || fpclassify(y) == FP_ZERO))
  {
    feraiseexcept(FE_INVALID);
  }
  else if(isinff(z)) // this is an over-approximation
  {
    feraiseexcept(FE_INVALID);
  }

  return __CPROVER_fmaf(x, y, z);
}

/* FUNCTION: fmal */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FENV_H_INCLUDED
#  include <fenv.h>
#  define __CPROVER_FENV_H_INCLUDED
#endif

long double fmal(long double x, long double y, long double z)
{
  if(
    (isinfl(x) || isinfl(y)) &&
    (fpclassify(x) == FP_ZERO || fpclassify(y) == FP_ZERO))
  {
    feraiseexcept(FE_INVALID);
  }
  else if(isinfl(z)) // this is an over-approximation
  {
    feraiseexcept(FE_INVALID);
  }

  return __CPROVER_fmal(x, y, z);
}

/* FUNCTION: __builtin_powi */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

double __builtin_inf(void);

double __builtin_powi(double x, int y)
{
  // see man pow (https://linux.die.net/man/3/pow), specialized for y being an
  // integer
  if(x == 1.0)
    return 1.0;
  else if(y == 0)
    return 1.0;
  else if(fpclassify(x) == FP_ZERO && y > 0)
  {
    if(y % 2 == 1)
      return x;
    else
      return +0.0;
  }
  else if(isinf(x) && __CPROVER_signd(x))
  {
    if(y < 0)
    {
      if(-y % 2 == 1)
        return -0.0;
      else
        return +0.0;
    }
    else
    {
      if(y % 2 == 1)
        return -__builtin_inf();
      else
        return __builtin_inf();
    }
  }
  else if(isinf(x) && !__CPROVER_signd(x))
  {
    if(y < 0)
      return +0.0;
    else
      return __builtin_inf();
  }
  else if(fpclassify(x) == FP_ZERO && y < 0)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    if(__CPROVER_signd(x) && -y % 2 == 1)
      return -HUGE_VAL;
    else
      return HUGE_VAL;
#pragma CPROVER check pop
  }
  else if(isnan(x))
  {
    // as libgcc (__powidf2 and its variants) computes it: x itself for
    // y == 1, and otherwise a product, which is the NaN result that the
    // architecture gives for the NaN operand x
    return y == 1 ? x : x + x;
  }

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(double) == 2 * sizeof(int32_t),
     "bit width of double is 2x bit width of int32_t");
  // https://martin.ankerl.com/2007/10/04/optimized-pow-approximation-for-java-and-c-c/
  union
  {
    double d;
    int32_t i[2];
  } u = {x};
  int32_t bias = (1 << 20) * ((1 << 10) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -90253 && exp_c <= 1);
#pragma CPROVER check push
#pragma CPROVER check disable "signed-overflow"
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  double mult_result = (double)(y) * (double)(u.i[1] - (bias + exp_c));
#else
  double mult_result = (double)(y) * (double)(u.i[0] - (bias + exp_c));
#endif
#pragma CPROVER check pop
  if(fabs(mult_result) > (double)(1 << 30))
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return y > 0 ? HUGE_VAL : 0.0;
#pragma CPROVER check pop
  }
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  u.i[1] = (int32_t)mult_result + (bias + exp_c);
  u.i[0] = 0;
#else
  u.i[0] = (int32_t)mult_result + (bias + exp_c);
  u.i[1] = 0;
#endif
  return u.d;
}

/* FUNCTION: __builtin_powif */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

float __builtin_inff(void);

float __builtin_powif(float x, int y)
{
  // see man pow (https://linux.die.net/man/3/pow), specialized for y being an
  // integer
  if(x == 1.0f)
    return 1.0f;
  else if(y == 0)
    return 1.0f;
  else if(fpclassify(x) == FP_ZERO && y > 0)
  {
    if(y % 2 == 1)
      return x;
    else
      return +0.0f;
  }
  else if(isinff(x) && __CPROVER_signf(x))
  {
    if(y < 0)
    {
      if(-y % 2 == 1)
        return -0.0f;
      else
        return +0.0f;
    }
    else
    {
      if(y % 2 == 1)
        return -__builtin_inff();
      else
        return __builtin_inff();
    }
  }
  else if(isinff(x) && !__CPROVER_signf(x))
  {
    if(y < 0)
      return +0.0f;
    else
      return __builtin_inff();
  }
  else if(fpclassify(x) == FP_ZERO && y < 0)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    if(__CPROVER_signf(x) && -y % 2 == 1)
    {
      return -HUGE_VALF;
    }
    else
      return HUGE_VALF;
#pragma CPROVER check pop
  }
  else if(isnanf(x))
  {
    // as libgcc (__powidf2 and its variants) computes it: x itself for
    // y == 1, and otherwise a product, which is the NaN result that the
    // architecture gives for the NaN operand x
    return y == 1 ? x : x + x;
  }

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(float) == sizeof(int32_t),
     "bit width of float and int32_t should match");
  union
  {
    float f;
    int32_t i;
  } u = {x};
  int32_t bias = (1 << 23) * ((1 << 7) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -722019 && exp_c <= 1);
#pragma CPROVER check push
#pragma CPROVER check disable "signed-overflow"
  float mult_result = (float)(y) * (float)(u.i - (bias + exp_c));
#pragma CPROVER check pop
  if(fabsf(mult_result) > (float)(1 << 30))
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return y > 0 ? HUGE_VALF : 0.0f;
#pragma CPROVER check pop
  }
  u.i = (int32_t)mult_result + (bias + exp_c);
  return u.f;
}

/* FUNCTION: __builtin_powil */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

#ifndef __CPROVER_FLOAT_H_INCLUDED
#  include <float.h>
#  define __CPROVER_FLOAT_H_INCLUDED
#endif

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

long double __builtin_infl(void);
double __builtin_powi(double, int);

long double __builtin_powil(long double x, int y)
{
  // see man pow (https://linux.die.net/man/3/pow), specialized for y being an
  // integer
  if(x == 1.0l)
    return 1.0l;
  else if(y == 0)
    return 1.0l;
  else if(fpclassify(x) == FP_ZERO && y > 0)
  {
    if(y % 2 == 1)
      return x;
    else
      return +0.0l;
  }
  else if(isinf(x) && __CPROVER_signld(x))
  {
    if(y < 0)
    {
      if(-y % 2 == 1)
        return -0.0l;
      else
        return +0.0l;
    }
    else
    {
      if(y % 2 == 1)
        return -__builtin_infl();
      else
        return __builtin_infl();
    }
  }
  else if(isinf(x) && !__CPROVER_signld(x))
  {
    if(y < 0)
      return +0.0f;
    else
      return __builtin_infl();
  }
  else if(fpclassify(x) == FP_ZERO && y < 0)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    if(__CPROVER_signld(x) && -y % 2 == 1)
    {
      return -HUGE_VALL;
    }
    else
      return HUGE_VALL;
#pragma CPROVER check pop
  }
  else if(isnan(x))
  {
    // as libgcc (__powidf2 and its variants) computes it: x itself for
    // y == 1, and otherwise a product, which is the NaN result that the
    // architecture gives for the NaN operand x
    return y == 1 ? x : x + x;
  }

#if LDBL_MAX_EXP == DBL_MAX_EXP
  return __builtin_powi(x, y);
#else
#  ifndef _MSC_VER
  _Static_assert
#  else
  static_assert
#  endif
    (sizeof(long double) % sizeof(int32_t) == 0,
     "bit width of long double is a multiple of bit width of int32_t");
  union U
  {
    long double l;
    int32_t i[sizeof(long double) / sizeof(int32_t)];
  } u = {x};
#  if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  int32_t exponent = u.i[sizeof(long double) / sizeof(int32_t) - 1];
#  else
  int32_t exponent = u.i[0];
#  endif
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -5641 && exp_c <= 1);
#  pragma CPROVER check push
#  pragma CPROVER check disable "signed-overflow"
  long double mult_result =
    (long double)y * (long double)(exponent - (bias + exp_c));
#  pragma CPROVER check pop
  if(fabsl(mult_result) > (long double)(1 << 30))
  {
    errno = ERANGE;
#  pragma CPROVER check push
#  pragma CPROVER check disable "float-overflow"
    return y > 0 ? HUGE_VALL : 0.0l;
#  pragma CPROVER check pop
  }
  int32_t result = (int32_t)mult_result + (bias + exp_c);
  union U result_u = {.i = {0}};
#  if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  result_u.i[sizeof(long double) / sizeof(int32_t) - 1] = result;
#  else
  result_u.i[0] = result;
#  endif
  return result_u.l;
#endif
}
