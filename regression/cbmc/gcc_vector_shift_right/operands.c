#include <assert.h>

#ifdef __GNUC__
typedef int v4si __attribute__((vector_size(16)));
typedef unsigned v4su __attribute__((vector_size(16)));
typedef char v8c __attribute__((vector_size(8)));
typedef unsigned char v8uc __attribute__((vector_size(8)));
enum e
{
  E0,
  E1
};
#endif

int main(void)
{
#ifdef __GNUC__
  v4si s = {-256, 256, -1, 0x40000000};
  v4su u = {0x80000000u, 256u, 0xffffffffu, 1u};
  v4si s_count = {1, 4, 31, 2};
  v4su u_count = {1u, 4u, 31u, 2u};

  // the shift counts may differ in their signedness from the shifted vector
  v4si r1 = s >> u_count;
  assert(r1[0] == -128 && r1[1] == 16 && r1[2] == -1 && r1[3] == 0x10000000);
  v4su r2 = u >> s_count;
  assert(r2[0] == 0x40000000u && r2[1] == 16u && r2[2] == 1u && r2[3] == 0u);
  v4su r3 = u << s_count;
  assert(r3[0] == 0u && r3[1] == 4096u && r3[2] == 0x80000000u && r3[3] == 4u);

  // a scalar shifted by a vector is converted to a vector with the scalar in
  // each element
  int i = -64;
  v4si r4 = i >> s_count;
  assert(r4[0] == -32 && r4[1] == -4 && r4[2] == -1 && r4[3] == -16);
  v4si r5 = 1 << (v4si){1, 4, 30, 2};
  assert(r5[0] == 2 && r5[1] == 16 && r5[2] == 0x40000000 && r5[3] == 4);
  v4su r6 = 0x80u >> u_count;
  assert(r6[0] == 0x40u && r6[1] == 8u && r6[2] == 0u && r6[3] == 0x20u);
  v8uc uc_count = {1, 2, 3, 4, 5, 6, 7, 0};
  v8uc r7 = 'c' >> uc_count;
  assert(r7[0] == 49 && r7[6] == 0 && r7[7] == 99);
  v4si r8 = E1 << (v4si){1, 4, 30, 2};
  assert(r8[1] == 16);

  // the scalar may be a character or an enumeration constant
  v8c c = {-128, 64, 2, -2, 0, 1, -1, 127};
  v8c r9 = c >> (char)1;
  assert(r9[1] == 32 && r9[2] == 1 && r9[7] == 63);
  v4si r10 = s >> E1;
  assert(r10[0] == -128 && r10[1] == 128);
#endif

  return 0;
}
