typedef char v8qi __attribute__((vector_size(8)));
typedef int v4si __attribute__((vector_size(16)));

struct member
{
  char c;
  v4si v;
};

int main()
{
  // The procedure call standard for 32-bit Arm (AAPCS) aligns vectors to at
  // most 8 bytes.
  __CPROVER_assert(_Alignof(v8qi) == 8, "_Alignof(v8qi)");
  __CPROVER_assert(_Alignof(v4si) == 8, "_Alignof(v4si)");
  __CPROVER_assert(
    __builtin_offsetof(struct member, v) == 8, "offsetof(struct member, v)");
  __CPROVER_assert(sizeof(struct member) == 24, "sizeof(struct member)");
  return 0;
}
