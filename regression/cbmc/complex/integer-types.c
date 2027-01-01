#include <assert.h>

// The real type of the complex x is an integer type with the size and
// signedness of T.
#define HAS_REAL_INTEGER_TYPE(x, T)                                            \
  (sizeof(x) == 2 * sizeof(T) && sizeof(__real__(x)) == sizeof(T) &&           \
   (__typeof__(__real__(x)))1 / 2 == 0 &&                                      \
   ((__typeof__(__real__(x)))(-1) < 0) == ((T)(-1) < 0))

int main(void)
{
#ifdef __GNUC__
  // Complex integer types are a GNU extension. The type specifiers other
  // than _Complex determine the real type, in any order.
  _Complex int ci = 7;
  int _Complex ic = 7;
  __complex__ int gi = 7;
  _Complex signed cs = 7;
  _Complex unsigned cu = 7;
  unsigned _Complex uc = 7;
  _Complex short csh = 7;
  _Complex unsigned short cush = 7;
  _Complex long cl = 7;
  long _Complex cl2 = 7;
  _Complex long int cli = 7;
  long _Complex int lci = 7;
  _Complex unsigned long cul = 7;
  _Complex long long cll = 7;
  long long _Complex llc = 7;
  _Complex unsigned long long cull = 7;
  _Complex char cc = 7;
  _Complex signed char csc = 7;
  unsigned _Complex char ucc = 7;

  assert(HAS_REAL_INTEGER_TYPE(ci, int));
  assert(HAS_REAL_INTEGER_TYPE(ic, int));
  assert(HAS_REAL_INTEGER_TYPE(gi, int));
  assert(HAS_REAL_INTEGER_TYPE(cs, int));
  assert(HAS_REAL_INTEGER_TYPE(cu, unsigned));
  assert(HAS_REAL_INTEGER_TYPE(uc, unsigned));
  assert(HAS_REAL_INTEGER_TYPE(csh, short));
  assert(HAS_REAL_INTEGER_TYPE(cush, unsigned short));
  assert(HAS_REAL_INTEGER_TYPE(cl, long));
  assert(HAS_REAL_INTEGER_TYPE(cl2, long));
  assert(HAS_REAL_INTEGER_TYPE(cli, long));
  assert(HAS_REAL_INTEGER_TYPE(lci, long));
  assert(HAS_REAL_INTEGER_TYPE(cul, unsigned long));
  assert(HAS_REAL_INTEGER_TYPE(cll, long long));
  assert(HAS_REAL_INTEGER_TYPE(llc, long long));
  assert(HAS_REAL_INTEGER_TYPE(cull, unsigned long long));
  assert(HAS_REAL_INTEGER_TYPE(cc, char));
  assert(HAS_REAL_INTEGER_TYPE(csc, signed char));
  assert(HAS_REAL_INTEGER_TYPE(ucc, unsigned char));

  // clang-format off
  assert(_Generic(ci, _Complex int: 1, default: 0));
  assert(_Generic(ic, _Complex int: 1, default: 0));
  assert(_Generic(cu, _Complex unsigned: 1, default: 0));
  assert(_Generic(cl, _Complex long: 1, default: 0));
  assert(_Generic(cll, _Complex long long: 1, default: 0));
  assert(_Generic(__real__ ci, int: 1, default: 0));
  assert(_Generic(__imag__ cl, long: 1, default: 0));
  // clang-format on

#  if defined(__SIZEOF_INT128__) && !defined(__clang__)
  // GCC accepts these, Clang rejects them
  _Complex __int128 ci128 = 7;
  _Complex unsigned __int128 cui128 = 7;
  assert(HAS_REAL_INTEGER_TYPE(ci128, __int128));
  assert(HAS_REAL_INTEGER_TYPE(cui128, unsigned __int128));
#  endif

  // the alignment is that of the real type
  struct S
  {
    char c;
    _Complex int z;
  };
  assert(__builtin_offsetof(struct S, z) == _Alignof(int));
  assert(sizeof(struct S) == _Alignof(int) + 2 * sizeof(int));

  // _Complex alone means _Complex double, also with qualifiers
  _Complex cd = 7;
  const __complex__ ccd = 7;
  assert(sizeof(cd) == sizeof(_Complex double));
  assert(sizeof(ccd) == sizeof(_Complex double));
  assert(__real__(cd / 2) == 3.5);
  assert(__real__(ccd / 2) == 3.5);

  // integer arithmetic
  assert(__real__(ci / 2) == 3 && __imag__(ci / 2) == 0);
  assert(__real__(cl / 2) == 3);
  assert(__real__(cll / 2) == 3);
  _Complex int w = 7 + 5i;
  assert(__real__(w / 2) == 3 && __imag__(w / 2) == 2);
  _Complex int q = w / (1 + 1i);
  assert(__real__ q == 6 && __imag__ q == -1);
  _Complex int a = 1 + 2i, b = 3 + 4i;
  assert(__real__(a * b) == -5 && __imag__(a * b) == 10);
  assert(__real__(a - b) == -2 && __imag__(a - b) == -2);
  _Complex int n = -w;
  assert(__real__ n == -7 && __imag__ n == -5);
  assert(__real__(cu - 8) == (unsigned)-1);
  assert(__real__(cull - 8) == (unsigned long long)-1);
  assert(w == 7 + 5i && w != 7 + 1i && ci == 7);

  // the real part of a complex long long is not rounded to double
  _Complex long long big = (1LL << 60) + 1;
  assert(__real__ big - (1LL << 60) == 1);

  // __real__ and __imag__ are lvalues
  __real__ w = 100;
  __imag__ w += 1;
  assert(__real__ w == 100 && __imag__ w == 6);
  ci++;
  assert(__real__ ci == 8 && __imag__ ci == 0);

  // conversions truncate each part, or discard the imaginary part
  _Complex int t = 2.7 + 3.9i;
  assert(__real__ t == 2 && __imag__ t == 3);
  _Complex double d = w;
  assert(__real__ d == 100.0 && __imag__ d == 6.0);
  int r = w;
  assert(r == 100);
#endif

  return 0;
}
