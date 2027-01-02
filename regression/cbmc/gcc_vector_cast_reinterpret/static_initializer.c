#include <assert.h>

#ifdef __GNUC__
typedef unsigned int v4su __attribute__((vector_size(16)));
typedef int v4si __attribute__((vector_size(16)));
typedef unsigned char v8qu __attribute__((vector_size(8)));
#endif

#ifdef __GNUC__
static v8qu file_scope = (v8qu)0x0102030405060708ull;
#endif

int main()
{
#ifdef __GNUC__
  // Clang (not GCC) accepts a cast of a compound literal in the initializer
  // of a block-scope static object.
  static const v4su block_scope = (v4su)(v4si){-1, 2, 3, 4};
  assert(block_scope[0] == 0xffffffffu && block_scope[3] == 4);

  static v8qu block_scope_integer = (v8qu)0x0102030405060708ull;
  for(int i = 0; i < 8; ++i)
    assert(block_scope_integer[i] == file_scope[i]);
#endif
  return 0;
}
