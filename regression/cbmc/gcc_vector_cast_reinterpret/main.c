#include <assert.h>

#ifdef __GNUC__
typedef unsigned char v8qu __attribute__((vector_size(8)));
typedef unsigned short v4hu __attribute__((vector_size(8)));
typedef unsigned int v4su __attribute__((vector_size(16)));
typedef float v4sf __attribute__((vector_size(16)));
typedef unsigned long long v1du __attribute__((vector_size(8)));
#endif

int main()
{
#ifdef __GNUC__
  // GCC: casts between vector types, and between vector and scalar types,
  // of the same size reinterpret the bits.
  v4hu a = {0x0102, 0x0304, 0x0506, 0x0708};
  v8qu b = (v8qu)a;
  assert(b[0] == 0x02 && b[1] == 0x01 && b[7] == 0x07);

  // the same number of elements: not an element-wise conversion
  v4sf f = {1.0f, 2.0f, 3.0f, 4.0f};
  v4su u = (v4su)f;
  assert(u[0] == 0x3f800000u && u[3] == 0x40800000u);
  v4sf g = (v4sf)u;
  assert(g[1] == 2.0f);

  // scalar to vector and back: not a broadcast
  unsigned long long x = 0x0102030405060708ull;
  v8qu c = (v8qu)x;
  assert(c[0] == 0x08 && c[7] == 0x01);
  v1du d = (v1du)c;
  assert(d[0] == x);
  assert((unsigned long long)c == x);

  // a scalar operand of arithmetic still is a broadcast
  v8qu e = c + 1;
  assert(e[0] == 0x09 && e[7] == 0x02);
#endif
  return 0;
}
