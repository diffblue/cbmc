// GNU __alignof__(expression) (the standard [expr.alignof] only has
// the type-id form): libstdc++'s __aligned_membuf spells its storage
// `alignas(__alignof__(_M_t)) unsigned char _M_storage[sizeof(_Tp)]`.
//
// The parenthesised operand names an object, not a type, so it must be
// disambiguated as for sizeof; the alignment it yields (4) then
// determines the layout of membuft.
//
// g++/clang++ accept and verify at runtime.
extern "C" void __CPROVER_assert(bool, const char *);

struct pairt
{
  int first;
  int second;
};

pairt _M_t;

struct membuft
{
  alignas(__alignof__(_M_t)) char storage;
};

int main()
{
  __CPROVER_assert(__alignof__(_M_t) == 4, "alignof of an lvalue");
  __CPROVER_assert(
    sizeof(membuft) == 4, "alignas(__alignof__(expr)) reaches layout");
  return 0;
}
