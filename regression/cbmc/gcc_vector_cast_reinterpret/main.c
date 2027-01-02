#include <assert.h>
#include <string.h>

#ifdef __GNUC__
typedef unsigned char v4qu __attribute__((vector_size(4)));
typedef unsigned char v8qu __attribute__((vector_size(8)));
typedef unsigned short v4hu __attribute__((vector_size(8)));
typedef unsigned int v4su __attribute__((vector_size(16)));
typedef float v4sf __attribute__((vector_size(16)));
typedef unsigned long long v1du __attribute__((vector_size(8)));
#endif

int main()
{
#ifdef __GNUC__
  // the byte order of the target (test.desc and big-endian.desc)
  unsigned short one = 1;
  unsigned char first_byte;
  memcpy(&first_byte, &one, 1);
  const int little_endian = first_byte == 1;

  // GCC: casts between vector types, and between vector and scalar types,
  // of the same size reinterpret the bits in memory order.
  v4hu a = {0x0102, 0x0304, 0x0506, 0x0708};
  v8qu b = (v8qu)a;
  assert(memcmp(&a, &b, sizeof(b)) == 0);
  if(little_endian)
    assert(b[0] == 0x02 && b[1] == 0x01 && b[7] == 0x07);
  else
    assert(b[0] == 0x01 && b[1] == 0x02 && b[7] == 0x08);

  // the same number of elements: not an element-wise conversion
  v4sf f = {1.0f, 2.0f, 3.0f, 4.0f};
  v4su u = (v4su)f;
  assert(u[0] == 0x3f800000u && u[3] == 0x40800000u);
  v4sf g = (v4sf)u;
  assert(g[1] == 2.0f);

  // scalar to vector and back: not a broadcast
  unsigned long long x = 0x0102030405060708ull;
  v8qu c = (v8qu)x;
  assert(memcmp(&x, &c, sizeof(c)) == 0);
  if(little_endian)
    assert(c[0] == 0x08 && c[7] == 0x01);
  else
    assert(c[0] == 0x01 && c[7] == 0x08);
  v1du d = (v1du)c;
  assert(d[0] == x);
  assert((unsigned long long)c == x);

  // the result of a comparison has type int
  int i = 3, j = 4;
  v4qu l = (v4qu)(i < j);
  if(little_endian)
    assert(l[0] == 1 && l[3] == 0);
  else
    assert(l[0] == 0 && l[3] == 1);

  // a scalar operand of arithmetic still is a broadcast
  v8qu e = c + 1;
  if(little_endian)
    assert(e[0] == 0x09 && e[7] == 0x02);
  else
    assert(e[0] == 0x02 && e[7] == 0x09);

  // a cast to void discards the vector
  (void)c;
#endif
  return 0;
}
