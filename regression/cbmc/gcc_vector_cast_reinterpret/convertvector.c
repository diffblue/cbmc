#include <assert.h>

#ifdef __GNUC__
typedef float v4sf __attribute__((vector_size(16)));
typedef int v4si __attribute__((vector_size(16)));
typedef unsigned char v4qu __attribute__((vector_size(4)));
typedef unsigned char v8qu __attribute__((vector_size(8)));
#endif

int main()
{
#ifdef __GNUC__
  v4sf f = {1.5f, -2.5f, 3.0f, 100.75f};
#  ifdef TO_SCALAR
  unsigned x = __builtin_convertvector((v4qu){1, 2, 3, 4}, unsigned);
#  elif defined(FROM_SCALAR)
  v4si w = __builtin_convertvector(1.0f, v4si);
#  elif defined(DIFFERENT_NUMBER_OF_ELEMENTS)
  v8qu w = __builtin_convertvector(f, v8qu);
#  else
  // __builtin_convertvector converts each element, unlike a cast
  v4si i = __builtin_convertvector(f, v4si);
  assert(i[0] == 1 && i[1] == -2 && i[2] == 3 && i[3] == 100);
  v4qu q = __builtin_convertvector(i, v4qu);
  assert(q[0] == 1 && q[1] == 254 && q[3] == 100);
#  endif
#endif
  return 0;
}
