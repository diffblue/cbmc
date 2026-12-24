// GCC accepts a variable-length array as a member of a structure in a
// function, which gcc -O2 makes of the size below: member(3) returns 1 with
// gcc -O0 and clang, and 2 with gcc -O2 (gcc 15).
static inline int member(int x)
{
  struct
  {
    int a[__builtin_constant_p(x) + 1];
  } s;
  return sizeof(s) / sizeof(int);
}

int main(void)
{
  int n = member(3);
  __CPROVER_assert(n == 1 || n == 2, "member");
  __CPROVER_assert(n == 1, "member may be 2");
  return 0;
}
