#include <assert.h>

#ifdef __GNUC__
typedef int v4si __attribute__((vector_size(16)));
typedef unsigned v4su __attribute__((vector_size(16)));
typedef short v8hi __attribute__((vector_size(16)));
#endif

int main(void)
{
#ifdef __GNUC__
  v4si s = {-256, 256, -1, 0x40000000};
  v4su u = {0x80000000u, 256u, 0xffffffffu, 1u};
  v4su u_count = {1u, 4u, 31u, 2u};

  // >>= is an arithmetic shift for signed and a logical shift for unsigned
  // elements, with a scalar or a vector shift count
  s >>= 1;
  assert(s[0] == -128 && s[1] == 128 && s[2] == -1 && s[3] == 0x20000000);
  u >>= 1;
  assert(u[0] == 0x40000000u && u[2] == 0x7fffffffu);
  s >>= u_count;
  assert(s[0] == -64 && s[1] == 8 && s[2] == -1 && s[3] == 0x08000000);
  u >>= (v4si){1, 4, 30, 0};
  assert(u[0] == 0x20000000u && u[1] == 8u && u[2] == 1u && u[3] == 0u);

  // <<= with a scalar or a vector shift count
  v8hi h = {1, 2, 3, 4, 0x100, 0x200, 0x300, 0x1000};
  h <<= 2;
  assert(h[0] == 4 && h[3] == 16 && h[4] == 0x400 && h[7] == 0x4000);
  u <<= u_count;
  assert(u[0] == 0x40000000u && u[1] == 128u && u[2] == 0x80000000u);
#endif

  return 0;
}
