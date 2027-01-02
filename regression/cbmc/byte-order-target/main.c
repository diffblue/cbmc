// The .desc files select a big-endian (-DEXPECT_BIG_ENDIAN) or a
// little-endian (-DEXPECT_LITTLE_ENDIAN) target, by --arch or by
// --big-endian or --little-endian, which need not have the byte order of
// the host whose gcc or clang preprocesses this file.
unsigned int htonl(unsigned int);
double exp(double);

// clang defines __BIG_ENDIAN__ or __LITTLE_ENDIAN__ for every architecture,
// gcc only for some: for powerpc, sh4 and hppa (-DGCC_ENDIAN_MACRO=1), but not
// for s390x or x86_64 (-DGCC_ENDIAN_MACRO=0). Without GCC_ENDIAN_MACRO, as for
// --big-endian, whose architecture is the host's, the test does not check
// whether gcc defines the target's macro.
#if defined(__clang__)
#  define ENDIAN_MACRO 1
#elif defined(GCC_ENDIAN_MACRO)
#  define ENDIAN_MACRO GCC_ENDIAN_MACRO
#endif

int main(void)
{
#if defined(EXPECT_BIG_ENDIAN)
#  if __BYTE_ORDER__ != __ORDER_BIG_ENDIAN__
  __CPROVER_assert(0, "__BYTE_ORDER__ is the target's");
#  endif
  // gcc defines __FLOAT_WORD_ORDER__, clang does not
#  if defined(__clang__) == defined(__FLOAT_WORD_ORDER__)
  __CPROVER_assert(0, "__FLOAT_WORD_ORDER__ is defined iff gcc");
#  elif !defined(__clang__) && __FLOAT_WORD_ORDER__ != __ORDER_BIG_ENDIAN__
  __CPROVER_assert(0, "__FLOAT_WORD_ORDER__ is the target's");
#  endif
#  if defined(ENDIAN_MACRO) && defined(__BIG_ENDIAN__) != ENDIAN_MACRO
  __CPROVER_assert(0, "__BIG_ENDIAN__ is defined as for the target");
#  endif
#  ifdef __LITTLE_ENDIAN__
  __CPROVER_assert(0, "__LITTLE_ENDIAN__ is not defined");
#  endif
  // the library model of htonl depends on __BYTE_ORDER__
  __CPROVER_assert(htonl(0x01020304u) == 0x01020304u, "htonl keeps bytes");
#elif defined(EXPECT_LITTLE_ENDIAN)
#  if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
  __CPROVER_assert(0, "__BYTE_ORDER__ is the target's");
#  endif
#  if defined(__clang__) == defined(__FLOAT_WORD_ORDER__)
  __CPROVER_assert(0, "__FLOAT_WORD_ORDER__ is defined iff gcc");
#  elif !defined(__clang__) && __FLOAT_WORD_ORDER__ != __ORDER_LITTLE_ENDIAN__
  __CPROVER_assert(0, "__FLOAT_WORD_ORDER__ is the target's");
#  endif
#  if defined(ENDIAN_MACRO) && defined(__LITTLE_ENDIAN__) != ENDIAN_MACRO
  __CPROVER_assert(0, "__LITTLE_ENDIAN__ is defined as for the target");
#  endif
#  ifdef __BIG_ENDIAN__
  __CPROVER_assert(0, "__BIG_ENDIAN__ is not defined");
#  endif
  __CPROVER_assert(htonl(0x01020304u) == 0x04030201u, "htonl swaps bytes");
#else
#  error "define EXPECT_BIG_ENDIAN or EXPECT_LITTLE_ENDIAN"
#endif

  // the library model of exp chooses the 32-bit word that holds the
  // exponent by __BYTE_ORDER__
  double e = exp(1.0);
  __CPROVER_assert(e > 2.0 && e < 3.0, "exp(1.0) is about e");

  return 0;
}
