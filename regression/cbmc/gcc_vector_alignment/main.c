#include <assert.h>

#ifdef __GNUC__
typedef char v8qi __attribute__((vector_size(8)));
typedef int v4si __attribute__((vector_size(16)));

struct member
{
  char c;
  v4si v;
};

struct tuple
{
  v8qi val[2];
};
#endif

int main()
{
#ifdef __GNUC__
  // GCC and Clang align vectors to their size (on AArch64 at most to 16).
  assert(_Alignof(v8qi) == 8);
  assert(_Alignof(v4si) == 16);
  assert(__builtin_offsetof(struct member, v) == 16);
  assert(sizeof(struct member) == 32);
  assert(_Alignof(struct tuple) == 8 && sizeof(struct tuple) == 16);
#endif
  return 0;
}
