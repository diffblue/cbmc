extern "C" void __CPROVER_assert(bool, const char *);
// the vector_size attribute follows the declarator, as in GCC's manual
typedef unsigned v4su __attribute__((vector_size(16)));
typedef unsigned char v16uc __attribute__((vector_size(16)));
typedef double v2df __attribute__((vector_size(16)));
int main()
{
  v4su u = {0x80000000u, 2u, 4u, 8u};
  v4su r = u >> 1;
  __CPROVER_assert(r[0] == 0x40000000u, "logical shift of unsigned elements");
  v16uc c = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16};
  __CPROVER_assert(c[15] == 16, "sixteen unsigned char elements");
  v2df d = {0.5, 1.5};
  __CPROVER_assert(d[1] == 1.5, "double elements");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
