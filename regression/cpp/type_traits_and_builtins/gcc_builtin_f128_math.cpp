// GCC _Float128 math builtins used by libstdc++ headers

#if defined(__GNUC__) && !defined(__clang__)

// g++ has __float128 on x86 only, and _Float128 in C++ since GCC 13
#  ifdef __x86_64__
typedef __float128 float128;
#  else
typedef _Float128 float128;
#  endif

float128 x = 1.0;

float128 test_fabs()
{
  return __builtin_fabsf128(x);
}

float128 test_sqrt()
{
  return __builtin_sqrtf128(x);
}

float128 test_copysign()
{
  return __builtin_copysignf128(x, x);
}

#endif

int main()
{
  return 0;
}
