// The .desc files select a big-endian (-DEXPECT_BIG_ENDIAN) or a
// little-endian (-DEXPECT_LITTLE_ENDIAN) target, by --arch or by
// --big-endian or --little-endian, which need not have the byte order of
// the host whose gcc or clang preprocesses this file.
unsigned int htonl(unsigned int);
double exp(double);

int main(void)
{
#if defined(EXPECT_BIG_ENDIAN)
#  if __BYTE_ORDER__ != __ORDER_BIG_ENDIAN__
  __CPROVER_assert(0, "__BYTE_ORDER__ is the target's");
#  endif
  // clang does not define __FLOAT_WORD_ORDER__
#  if defined(__FLOAT_WORD_ORDER__) &&                                         \
    __FLOAT_WORD_ORDER__ != __ORDER_BIG_ENDIAN__
  __CPROVER_assert(0, "__FLOAT_WORD_ORDER__ is the target's");
#  endif
#  ifdef __LITTLE_ENDIAN__
  __CPROVER_assert(0, "__LITTLE_ENDIAN__ is not defined");
#  endif
  // clang defines __BIG_ENDIAN__ for every big-endian architecture
#  if defined(__clang__) && !defined(__BIG_ENDIAN__)
  __CPROVER_assert(0, "__BIG_ENDIAN__ is defined");
#  endif
  // the library model of htonl depends on __BYTE_ORDER__
  __CPROVER_assert(htonl(0x01020304u) == 0x01020304u, "htonl keeps bytes");
#elif defined(EXPECT_LITTLE_ENDIAN)
#  if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
  __CPROVER_assert(0, "__BYTE_ORDER__ is the target's");
#  endif
#  if defined(__FLOAT_WORD_ORDER__) &&                                         \
    __FLOAT_WORD_ORDER__ != __ORDER_LITTLE_ENDIAN__
  __CPROVER_assert(0, "__FLOAT_WORD_ORDER__ is the target's");
#  endif
#  ifdef __BIG_ENDIAN__
  __CPROVER_assert(0, "__BIG_ENDIAN__ is not defined");
#  endif
#  if defined(__clang__) && !defined(__LITTLE_ENDIAN__)
  __CPROVER_assert(0, "__LITTLE_ENDIAN__ is defined");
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
