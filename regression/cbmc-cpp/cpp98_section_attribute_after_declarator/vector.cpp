extern "C" void __CPROVER_assert(bool, const char *);

// GCC's vector_size attribute after a declarator applies to the type the
// declaration specifiers name, as GCC's own built-in headers write it
typedef char char8 __attribute__((vector_size(8)));
typedef unsigned short ushort8 __attribute__((__vector_size__(16)));

int main()
{
  char8 c = {1, 2, 3, 4, 5, 6, 7, 8};
  __CPROVER_assert(sizeof(c) == 8 && sizeof(c[0]) == 1, "char lanes");
  __CPROVER_assert(c[7] == 8, "char lane value");

  ushort8 u = {1, 2, 3, 4, 5, 6, 7, 0xffff};
  __CPROVER_assert(
    sizeof(u) == 16 && sizeof(u[0]) == 2, "unsigned short lanes");
  __CPROVER_assert(u[7] > 0, "unsigned lanes");

  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
