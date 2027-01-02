/* FUNCTION: fabsf128 */

// Models of the math functions for _Float128 (IEEE binary128), the
// counterparts of the long double ones in math.c. They use the
// __CPROVER_*f128 built-ins, which take and return binary128 values: the
// long double ones would convert to long double, which is the x87 extended
// format on x86 and cannot represent all binary128 values.

__CPROVER_Float128 fabsf128(__CPROVER_Float128 x)
{
  return __CPROVER_fabsf128(x);
}

/* FUNCTION: __builtin_fabsf128 */

__CPROVER_Float128 __builtin_fabsf128(__CPROVER_Float128 x)
{
  return __CPROVER_fabsf128(x);
}

/* FUNCTION: __finitef128 */

int __finitef128(__CPROVER_Float128 x)
{
  return __CPROVER_isfinitef128(x);
}

/* FUNCTION: __isinff128 */

int __isinff128(__CPROVER_Float128 x)
{
  return __CPROVER_isinff128(x);
}

/* FUNCTION: __isnanf128 */

int __isnanf128(__CPROVER_Float128 x)
{
  return __CPROVER_isnanf128(x);
}

/* FUNCTION: __fpclassifyf128 */

#ifndef __CPROVER_MATH_H_INCLUDED
#  include <math.h>
#  define __CPROVER_MATH_H_INCLUDED
#endif

int __fpclassifyf128(__CPROVER_Float128 x)
{
__CPROVER_HIDE:
  return __CPROVER_fpclassify(
    FP_NAN, FP_INFINITE, FP_NORMAL, FP_SUBNORMAL, FP_ZERO, x);
}

/* FUNCTION: sinf128 */

__CPROVER_Float128 __VERIFIER_nondet_float128(void);

__CPROVER_Float128 sinf128(__CPROVER_Float128 x)
{
  // gross over-approximation
  __CPROVER_Float128 ret = __VERIFIER_nondet_float128();

  if(__CPROVER_isinff128(x) || __CPROVER_isnanf128(x))
    __CPROVER_assume(__CPROVER_isnanf128(ret));
  else
  {
    __CPROVER_assume(ret <= 1);
    __CPROVER_assume(ret >= -1);
    __CPROVER_assume(x != 0 || ret == 0);
  }

  return ret;
}

/* FUNCTION: cosf128 */

__CPROVER_Float128 __VERIFIER_nondet_float128(void);

__CPROVER_Float128 cosf128(__CPROVER_Float128 x)
{
  // gross over-approximation
  __CPROVER_Float128 ret = __VERIFIER_nondet_float128();

  if(__CPROVER_isinff128(x) || __CPROVER_isnanf128(x))
    __CPROVER_assume(__CPROVER_isnanf128(ret));
  else
  {
    __CPROVER_assume(ret <= 1);
    __CPROVER_assume(ret >= -1);
    __CPROVER_assume(x != 0 || ret == 1);
  }

  return ret;
}

/* ISO 9899:2011
 * The nan functions return a quiet NaN, if available, with content
 * indicated through tagp.
 */

/* FUNCTION: __builtin_nanf128 */

#ifndef __CPROVER_LIMITS_H_INCLUDED
#  include <limits.h>
#  define __CPROVER_LIMITS_H_INCLUDED
#endif

__CPROVER_Float128 __builtin_nanf128(const char *str)
{
  // the 'str' argument is not yet used
__CPROVER_HIDE:;
  (void)*str;
  // CBMC's NaN, as computed by 0 / 0, has only the least significant fraction
  // bit set, which IEEE 754-2008 6.2.1 recommends for signaling NaNs.
  // Construct a quiet NaN instead: the top 20 bits are the sign (clear), the
  // 15 exponent bits (set) and the most significant fraction bit (set).
  union
  {
    __CPROVER_Float128 f;
#ifdef LIBRARY_CHECK
    unsigned long long bv;
#else
    __CPROVER_bitvector[128] bv;
#endif
  } u;
  u.bv = 0x7fff8;
  u.bv <<= CHAR_BIT * sizeof(u.bv) - 20;
  return u.f;
}

/* FUNCTION: nanf128 */

#ifndef __CPROVER_LIMITS_H_INCLUDED
#  include <limits.h>
#  define __CPROVER_LIMITS_H_INCLUDED
#endif

__CPROVER_Float128 nanf128(const char *str)
{
  // the 'str' argument is not yet used
__CPROVER_HIDE:;
  (void)*str;
  // CBMC's NaN, as computed by 0 / 0, has only the least significant fraction
  // bit set, which IEEE 754-2008 6.2.1 recommends for signaling NaNs.
  // Construct a quiet NaN instead: the top 20 bits are the sign (clear), the
  // 15 exponent bits (set) and the most significant fraction bit (set).
  union
  {
    __CPROVER_Float128 f;
#ifdef LIBRARY_CHECK
    unsigned long long bv;
#else
    __CPROVER_bitvector[128] bv;
#endif
  } u;
  u.bv = 0x7fff8;
  u.bv <<= CHAR_BIT * sizeof(u.bv) - 20;
  return u.f;
}

/* FUNCTION: nextUpf128 */

// IEEE 754-2008 nextUp, although similar to C's nextafter / nexttoward

union mixf128
{
  __CPROVER_Float128 f;
#ifdef LIBRARY_CHECK
  long long int bv;
#else
  __CPROVER_bitvector[128] bv;
#endif
};

__CPROVER_Float128 nextUpf128(__CPROVER_Float128 d)
{
__CPROVER_HIDE:;
  if(__CPROVER_isnanf128(d))
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return (__CPROVER_Float128)0.0 / (__CPROVER_Float128)0.0; // NaN
#pragma CPROVER check pop
  else if(d == 0)
  {
    union mixf128 m;
    m.bv = 0x1;
    return m.f;
  }
  else if(d > 0)
  {
    if(__CPROVER_isinff128(d))
      return d;

    union mixf128 m;
    m.f = d;
    ++m.bv;
    return m.f;
  }
  else
  {
    // assert(d < 0);

    union mixf128 m;
    m.f = d;
    --m.bv;
    return m.f;
  }
}

/* FUNCTION: sqrtf128 */

/* See sqrtf in math.c. */

#ifndef __CPROVER_FENV_H_INCLUDED
#  include <fenv.h>
#  define __CPROVER_FENV_H_INCLUDED
#endif

__CPROVER_Float128 nextUpf128(__CPROVER_Float128 f);

__CPROVER_Float128 __VERIFIER_nondet_float128(void);

extern int __CPROVER_rounding_mode;

__CPROVER_Float128 sqrtf128(__CPROVER_Float128 f)
{
__CPROVER_HIDE:;

  if(f < 0)
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return (__CPROVER_Float128)0.0 / (__CPROVER_Float128)0.0; // NaN
#pragma CPROVER check pop
  else if(
    __CPROVER_isinff128(f) || // +Inf only
    f == 0 ||                 // Includes -0
    __CPROVER_isnanf128(f))
  {
    return f;
  }
  else
  {
    // The square root of any positive (normal or subnormal) number is
    // normal. Pick the normal number lower such that
    // lower <= sqrt(f) < upper, where upper is the next number.
    __CPROVER_Float128 lower = __VERIFIER_nondet_float128();
    __CPROVER_assume(lower > 0);
    __CPROVER_assume(__CPROVER_isnormalf128(lower));
    __CPROVER_Float128 upper = nextUpf128(lower);

    // Compare squares exactly: fma(a, b, -f) computes a * b - f with a single
    // rounding, and rounding upward (downward) preserves whether the exact
    // result is positive (non-negative). Note that upper may be +Inf.
    const int rounding_mode = fegetround();
    const int saved_rounding_mode = __CPROVER_rounding_mode;
    __CPROVER_rounding_mode = 2; // upward
    __CPROVER_assume(__CPROVER_fmaf128(lower, lower, -f) <= 0);
    __CPROVER_assume(__CPROVER_fmaf128(upper, upper, -f) > 0);
    __CPROVER_rounding_mode = 1; // downward
    // Let lower = M * q and upper = (M + 1) * q, with q the distance between
    // them. Then f is an integer multiple of q * q. When rounding to nearest,
    // lower is the result iff f < (M + 1/2)^2 * q^2, i.e., iff
    // f <= M * (M + 1) * q^2 = lower * upper. There are no ties.
    const int lower_is_nearer = __CPROVER_fmaf128(lower, upper, -f) >= 0;
    // lower * lower == f (as lower * lower <= f holds)
    const int is_exact = __CPROVER_fmaf128(lower, lower, -f) >= 0;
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
      return __VERIFIER_nondet_float128();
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
 */

/* FUNCTION: fmaxf128 */

// TODO: should call a __CPROVER function, which can be converted to SMT-LIB
__CPROVER_Float128 fmaxf128(__CPROVER_Float128 f, __CPROVER_Float128 g)
{
  return ((f >= g) || __CPROVER_isnanf128(g)) ? f : g;
}

/* ISO 9899:2011
 * The fmin functions are analogous to the fmax functions in their
 * treatment of NaNs.
 */

/* FUNCTION: fminf128 */

// TODO: should call a __CPROVER function, which can be converted to SMT-LIB
__CPROVER_Float128 fminf128(__CPROVER_Float128 f, __CPROVER_Float128 g)
{
  return ((f <= g) || __CPROVER_isnanf128(g)) ? f : g;
}

/* ISO 9899:2011
 * The fdim functions determine the positive difference between their
 * arguments:
 *     x - y if x > y
 *     +0    if x <= y
 * A range error may occur.
 */

/* FUNCTION: fdimf128 */

__CPROVER_Float128 fdimf128(__CPROVER_Float128 f, __CPROVER_Float128 g)
{
  return ((f > g) ? f - g : (__CPROVER_Float128)0.0);
}

/* FUNCTION: ceilf128 */

__CPROVER_Float128 ceilf128(__CPROVER_Float128 x)
{
  return __CPROVER_round_to_integralf128(x, 2); // FE_UPWARD
}

/* FUNCTION: floorf128 */

__CPROVER_Float128 floorf128(__CPROVER_Float128 x)
{
  return __CPROVER_round_to_integralf128(x, 1); // FE_DOWNWARD
}

/* FUNCTION: truncf128 */

__CPROVER_Float128 truncf128(__CPROVER_Float128 x)
{
  return __CPROVER_round_to_integralf128(x, 3); // FE_TOWARDZERO
}

/* FUNCTION: roundf128 */

__CPROVER_Float128 roundf128(__CPROVER_Float128 x)
{
  return __CPROVER_round_to_integralf128(x, 4); // RNA
}

/* FUNCTION: nearbyintf128 */

extern int __CPROVER_rounding_mode;

__CPROVER_Float128 nearbyintf128(__CPROVER_Float128 x)
{
  return __CPROVER_round_to_integralf128(x, __CPROVER_rounding_mode);
}

/* FUNCTION: rintf128 */

extern int __CPROVER_rounding_mode;

__CPROVER_Float128 rintf128(__CPROVER_Float128 x)
{
  return __CPROVER_round_to_integralf128(x, __CPROVER_rounding_mode);
}

/* FUNCTION: lrintf128 */

extern int __CPROVER_rounding_mode;

long int lrintf128(__CPROVER_Float128 x)
{
  __CPROVER_Float128 rti =
    __CPROVER_round_to_integralf128(x, __CPROVER_rounding_mode);
  return (long int)rti;
}

/* FUNCTION: llrintf128 */

extern int __CPROVER_rounding_mode;

long long int llrintf128(__CPROVER_Float128 x)
{
  __CPROVER_Float128 rti =
    __CPROVER_round_to_integralf128(x, __CPROVER_rounding_mode);
  return (long long int)rti;
}

/* FUNCTION: lroundf128 */

long int lroundf128(__CPROVER_Float128 x)
{
  __CPROVER_Float128 rti = __CPROVER_round_to_integralf128(x, 4); // RNA
  return (long int)rti;
}

/* FUNCTION: llroundf128 */

long long int llroundf128(__CPROVER_Float128 x)
{
  __CPROVER_Float128 rti = __CPROVER_round_to_integralf128(x, 4); // RNA
  return (long long int)rti;
}

/* FUNCTION: modff128 */

__CPROVER_Float128 modff128(__CPROVER_Float128 x, __CPROVER_Float128 *iptr)
{
  *iptr = __CPROVER_round_to_integralf128(x, 3); // FE_TOWARDZERO
  return (x - *iptr);
}

/* FUNCTION: __sort_of_CPROVER_remainderf128 */
// TODO : Should be a real __CPROVER function to convert to SMT-LIB

__CPROVER_Float128 __sort_of_CPROVER_remainderf128(
  int rounding_mode,
  __CPROVER_Float128 x,
  __CPROVER_Float128 y)
{
  if(x == 0 || __CPROVER_isinff128(y))
    return x;

  // unlike the float and double versions, there is no wider format to
  // compute in
  __CPROVER_Float128 div = x / y;
  __CPROVER_Float128 n = __CPROVER_round_to_integralf128(div, rounding_mode);
  __CPROVER_Float128 res = (-y * n) + x; // TODO : FMA would be an improvement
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

/* FUNCTION: fmodf128 */

__CPROVER_Float128 fmodf128(__CPROVER_Float128 x, __CPROVER_Float128 y)
{
  return __CPROVER_fmodf128(x, y);
}

/* ISO 9899:2011
 *
 * The remainder functions compute the remainder x REM y required by
 * IEC 60559.
 */

/* FUNCTION: remainderf128 */

#ifndef __CPROVER_FENV_H_INCLUDED
#  include <fenv.h>
#  define __CPROVER_FENV_H_INCLUDED
#endif

__CPROVER_Float128 __sort_of_CPROVER_remainderf128(
  int rounding_mode,
  __CPROVER_Float128 x,
  __CPROVER_Float128 y);

__CPROVER_Float128 remainderf128(__CPROVER_Float128 x, __CPROVER_Float128 y)
{
  return __sort_of_CPROVER_remainderf128(FE_TONEAREST, x, y);
}

/* ISO 9899:2011
 * The copysign functions produce a value with the magnitude of x and
 * the sign of y. They produce a NaN (with the sign of y) if x is a
 * NaN.
 */

/* FUNCTION: copysignf128 */

__CPROVER_Float128 fabsf128(__CPROVER_Float128 x);

__CPROVER_Float128 copysignf128(__CPROVER_Float128 x, __CPROVER_Float128 y)
{
  __CPROVER_Float128 abs = fabsf128(x);
  return (__CPROVER_signf128(y)) ? -abs : abs;
}

/* FUNCTION: __builtin_copysignf128 */

__CPROVER_Float128 fabsf128(__CPROVER_Float128 x);

__CPROVER_Float128
__builtin_copysignf128(__CPROVER_Float128 x, __CPROVER_Float128 y)
{
  __CPROVER_Float128 abs = fabsf128(x);
  return (__CPROVER_signf128(y)) ? -abs : abs;
}

/* FUNCTION: exp2f128 */

__CPROVER_Float128 powf128(__CPROVER_Float128 x, __CPROVER_Float128 y);

__CPROVER_Float128 exp2f128(__CPROVER_Float128 x)
{
  return powf128(2, x);
}

/* FUNCTION: expf128 */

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

__CPROVER_Float128 expf128(__CPROVER_Float128 x)
{
  if(
    __CPROVER_isnanf128(x) ||
    (__CPROVER_isinff128(x) && !__CPROVER_signf128(x)))
    return x;
  else if(__CPROVER_isinff128(x) && __CPROVER_signf128(x))
    return +0.0;
  // underflow/overflow when the result is not representable in 15 exponent
  // bits
  else if(x < -16384 * (__CPROVER_Float128)M_LN2)
  {
    errno = ERANGE;
    return 0.0;
  }
  else if(x > 16384 * (__CPROVER_Float128)M_LN2)
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return __CPROVER_inff128();
#pragma CPROVER check pop
  }

  // Nicol N. Schraudolph: A Fast, Compact Approximation of the Exponential
  // Function. Neural Computation 11(4), 1999
  // https://schraudolph.org/pubs/Schraudolph99.pdf
  // The approximation computes the most significant 32 bits of the result.
  // 16 is 32 - 1 sign bit - 15 exponent bits
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_a_x =
    (int32_t)(x / (__CPROVER_Float128)M_LN2 * (__CPROVER_Float128)(1 << 16)) +
    bias;
  // 5641 is 2^16 * [1 - [ln(ln(2)) + 1] / ln(2)] rounded up -- see Appendix
  // of Schraudolph's paper
  int32_t lower = exp_a_x - 5641;
  int32_t upper = exp_a_x + 1;
  // The approximation holds for the encodings of normal numbers. Keep the
  // result a non-negative number: below the least normal one, the integer
  // can be negative, and above the largest finite one, it can encode a NaN.
  if(lower < 0)
    lower = 0;
  if(upper < 0)
    upper = 0;
  else if(upper > 0x7FFF0000)
    upper = 0x7FFF0000;
  int32_t result = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(result >= lower);
  __CPROVER_assume(result <= upper);

#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(__CPROVER_Float128) % sizeof(int32_t) == 0,
     "bit width of _Float128 is a multiple of bit width of int32_t");
  union
  {
    __CPROVER_Float128 f;
    int32_t i[sizeof(__CPROVER_Float128) / sizeof(int32_t)];
  } u = {.i = {0}};
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  u.i[sizeof(__CPROVER_Float128) / sizeof(int32_t) - 1] = result;
#else
  u.i[0] = result;
#endif
  return u.f;
}

/* FUNCTION: logf128 */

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

__CPROVER_Float128 logf128(__CPROVER_Float128 x)
{
  if(
    __CPROVER_isnanf128(x) ||
    (__CPROVER_isinff128(x) && !__CPROVER_signf128(x)))
    return x;
  else if(x == 1)
    return +0.0;
  else if(x == 0) // +0 or -0
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -__CPROVER_inff128();
#pragma CPROVER check pop
  }
  else if(__CPROVER_signf128(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return (__CPROVER_Float128)0.0 / (__CPROVER_Float128)0.0;
#pragma CPROVER check pop
  }

  // Schraudolph-style fast logarithm: invert the linear formula of expf128
  // on the most significant 32 bits of x (1 sign bit, 15 exponent bits and
  // 16 fraction bits).
  // https://martin.ankerl.com/2007/10/04/optimized-pow-approximation-for-java-and-c-c/
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -5641 && exp_c <= 1);
#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(__CPROVER_Float128) % sizeof(int32_t) == 0,
     "bit width of _Float128 is a multiple of bit width of int32_t");
  union
  {
    __CPROVER_Float128 f;
    int32_t i[sizeof(__CPROVER_Float128) / sizeof(int32_t)];
  } u = {x};
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  int32_t exp_a_x = u.i[sizeof(__CPROVER_Float128) / sizeof(int32_t) - 1];
#else
  int32_t exp_a_x = u.i[0];
#endif
  return ((__CPROVER_Float128)exp_a_x - (__CPROVER_Float128)(bias + exp_c)) *
         (__CPROVER_Float128)M_LN2 / (__CPROVER_Float128)(1 << 16);
}

/* FUNCTION: log2f128 */

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

__CPROVER_Float128 log2f128(__CPROVER_Float128 x)
{
  if(
    __CPROVER_isnanf128(x) ||
    (__CPROVER_isinff128(x) && !__CPROVER_signf128(x)))
    return x;
  else if(x == 1)
    return +0.0;
  else if(x == 0) // +0 or -0
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -__CPROVER_inff128();
#pragma CPROVER check pop
  }
  else if(__CPROVER_signf128(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return (__CPROVER_Float128)0.0 / (__CPROVER_Float128)0.0;
#pragma CPROVER check pop
  }

  // Schraudolph-style fast log2: as in logf128, but without the factor
  // M_LN2.
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -5641 && exp_c <= 1);
#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(__CPROVER_Float128) % sizeof(int32_t) == 0,
     "bit width of _Float128 is a multiple of bit width of int32_t");
  union
  {
    __CPROVER_Float128 f;
    int32_t i[sizeof(__CPROVER_Float128) / sizeof(int32_t)];
  } u = {x};
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  int32_t exp_a_x = u.i[sizeof(__CPROVER_Float128) / sizeof(int32_t) - 1];
#else
  int32_t exp_a_x = u.i[0];
#endif
  return ((__CPROVER_Float128)exp_a_x - (__CPROVER_Float128)(bias + exp_c)) /
         (__CPROVER_Float128)(1 << 16);
}

/* FUNCTION: log10f128 */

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

__CPROVER_Float128 log10f128(__CPROVER_Float128 x)
{
  if(
    __CPROVER_isnanf128(x) ||
    (__CPROVER_isinff128(x) && !__CPROVER_signf128(x)))
    return x;
  else if(x == 1)
    return +0.0;
  else if(x == 0) // +0 or -0
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return -__CPROVER_inff128();
#pragma CPROVER check pop
  }
  else if(__CPROVER_signf128(x))
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return (__CPROVER_Float128)0.0 / (__CPROVER_Float128)0.0;
#pragma CPROVER check pop
  }

  // Schraudolph-style fast log10: as in logf128, but with the factor
  // ln(2)/ln(10) instead of M_LN2.
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -5641 && exp_c <= 1);
#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(__CPROVER_Float128) % sizeof(int32_t) == 0,
     "bit width of _Float128 is a multiple of bit width of int32_t");
  union
  {
    __CPROVER_Float128 f;
    int32_t i[sizeof(__CPROVER_Float128) / sizeof(int32_t)];
  } u = {x};
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  int32_t exp_a_x = u.i[sizeof(__CPROVER_Float128) / sizeof(int32_t) - 1];
#else
  int32_t exp_a_x = u.i[0];
#endif
  return ((__CPROVER_Float128)exp_a_x - (__CPROVER_Float128)(bias + exp_c)) *
         ((__CPROVER_Float128)M_LN2 / (__CPROVER_Float128)M_LN10) /
         (__CPROVER_Float128)(1 << 16);
}

/* FUNCTION: powf128 */

#ifndef __CPROVER_STDINT_H_INCLUDED
#  include <stdint.h>
#  define __CPROVER_STDINT_H_INCLUDED
#endif

#ifndef __CPROVER_ERRNO_H_INCLUDED
#  include <errno.h>
#  define __CPROVER_ERRNO_H_INCLUDED
#endif

int32_t __VERIFIER_nondet_int32_t(void);

__CPROVER_Float128 nearbyintf128(__CPROVER_Float128 x);
__CPROVER_Float128 fabsf128(__CPROVER_Float128 x);
__CPROVER_Float128 fmodf128(__CPROVER_Float128 x, __CPROVER_Float128 y);

__CPROVER_Float128 powf128(__CPROVER_Float128 x, __CPROVER_Float128 y)
{
  // whether y is an odd integer, without fmod: y / 2 is exact
  const int y_odd = __CPROVER_isfinitef128(y) &&
                    __CPROVER_round_to_integralf128(y, 3) == y &&
                    __CPROVER_round_to_integralf128(y / 2, 3) != y / 2;
  // see man pow (https://linux.die.net/man/3/pow)
  if(
    __CPROVER_isfinitef128(x) && __CPROVER_signf128(x) &&
    __CPROVER_isfinitef128(y) && nearbyintf128(y) != y)
  {
    errno = EDOM;
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return (__CPROVER_Float128)0.0 / (__CPROVER_Float128)0.0;
#pragma CPROVER check pop
  }
  else if(x == 1)
    return 1;
  else if(y == 0) // +0 or -0
    return 1;
  else if(x == 0 && !__CPROVER_signf128(y))
  {
    if(y_odd)
      return x;
    else
      return +0.0;
  }
  else if(__CPROVER_isinff128(y))
  {
    // x == 1 and y-is-zero caught above
    if(x == -1)
      return 1;
    else if(__CPROVER_signf128(y))
    {
      if(fabsf128(x) < 1)
        return __CPROVER_inff128();
      else
        return +0.0;
    }
    else
    {
      if(fabsf128(x) < 1)
        return +0.0;
      else
        return __CPROVER_inff128();
    }
  }
  else if(__CPROVER_isinff128(x) && __CPROVER_signf128(x))
  {
    if(__CPROVER_signf128(y))
    {
      if(y_odd)
        return -0.0;
      else
        return +0.0;
    }
    else
    {
      if(y_odd)
        return -__CPROVER_inff128();
      else
        return __CPROVER_inff128();
    }
  }
  else if(__CPROVER_isinff128(x) && !__CPROVER_signf128(x))
  {
    if(__CPROVER_signf128(y))
      return +0.0;
    else
      return __CPROVER_inff128();
  }
  else if(x == 0 && __CPROVER_signf128(y))
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    if(__CPROVER_signf128(x) && y_odd)
    {
      return -__CPROVER_inff128();
    }
    else
      return __CPROVER_inff128();
#pragma CPROVER check pop
  }
  else if(__CPROVER_isnanf128(x) || __CPROVER_isnanf128(y))
#pragma CPROVER check push
#pragma CPROVER check disable "float-div-by-zero"
#pragma CPROVER check disable "nan"
    return (__CPROVER_Float128)0.0 / (__CPROVER_Float128)0.0;
#pragma CPROVER check pop

  // Schraudolph-style fast pow: pow(x, y) = exp(y * log(x)) is implemented
  // by extracting the most significant 32 bits of x as in logf128,
  // multiplying by y, and writing the result back as in expf128.
  int32_t bias = (1 << 16) * ((1 << 14) - 1);
  int32_t exp_c = __VERIFIER_nondet_int32_t();
  __CPROVER_assume(exp_c >= -5641 && exp_c <= 1);
#ifndef _MSC_VER
  _Static_assert
#else
  static_assert
#endif
    (sizeof(__CPROVER_Float128) % sizeof(int32_t) == 0,
     "bit width of _Float128 is a multiple of bit width of int32_t");
  union U
  {
    __CPROVER_Float128 f;
    int32_t i[sizeof(__CPROVER_Float128) / sizeof(int32_t)];
  } u = {fabsf128(x)};
  const int negative = __CPROVER_signf128(x) && y_odd;
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  int32_t exponent = u.i[sizeof(__CPROVER_Float128) / sizeof(int32_t) - 1];
#else
  int32_t exponent = u.i[0];
#endif

#pragma CPROVER check push
#pragma CPROVER check disable "signed-overflow"
  __CPROVER_Float128 mult_result =
    y * (__CPROVER_Float128)(exponent - (bias + exp_c));
#pragma CPROVER check pop
  if(fabsf128(mult_result) > (__CPROVER_Float128)(1 << 30))
  {
    errno = ERANGE;
#pragma CPROVER check push
#pragma CPROVER check disable "float-overflow"
    return mult_result > 0
             ? (negative ? -__CPROVER_inff128() : __CPROVER_inff128())
             : (negative ? -(__CPROVER_Float128)0.0 : (__CPROVER_Float128)0.0);
#pragma CPROVER check pop
  }
  int32_t result = (int32_t)mult_result + (bias + exp_c);
  // The approximation holds for the encodings of normal numbers. Keep the
  // result a non-negative number: below the least normal one, the integer
  // can be negative, and above the largest finite one, it can encode a NaN.
  if(result < 0)
    result = 0;
  else if(result > 0x7FFF0000)
    result = 0x7FFF0000;
  // the sign of a negative x raised to an odd integer
  if(negative)
    result = (int32_t)((uint32_t)result | 0x80000000u);

  union U result_u = {.i = {0}};
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  result_u.i[sizeof(__CPROVER_Float128) / sizeof(int32_t) - 1] = result;
#else
  result_u.i[0] = result;
#endif
  return result_u.f;
}

/* FUNCTION: fmaf128 */

#ifndef __CPROVER_FENV_H_INCLUDED
#  include <fenv.h>
#  define __CPROVER_FENV_H_INCLUDED
#endif

__CPROVER_Float128
fmaf128(__CPROVER_Float128 x, __CPROVER_Float128 y, __CPROVER_Float128 z)
{
  // IEEE 754: raise FE_INVALID for 0*inf or inf+(-inf)
  if((__CPROVER_isinff128(x) || __CPROVER_isinff128(y)) && (x == 0 || y == 0))
  {
    feraiseexcept(FE_INVALID);
  }
  else if(__CPROVER_isinff128(z)) // this is an over-approximation
  {
    feraiseexcept(FE_INVALID);
  }

  return __CPROVER_fmaf128(x, y, z);
}
