// 1/0 is not folded by the simplifier, so it is not a compile-time constant
// expression; using it as a file-scope array size must be rejected, as GCC
// and Clang do.  Outside constant expressions clang 18 and 20 answer 1 for
// __builtin_constant_p(1 / 0) (clang 21 answers 0), which must not make 1/0
// a constant expression.
int a[1 / 0];

int main()
{
  return 0;
}
