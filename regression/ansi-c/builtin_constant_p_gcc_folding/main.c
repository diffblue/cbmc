// In GCC mode, CBMC approximates the folding of GCC's front end by its own
// simplifier, which folds less than GCC in some cases and more in others.
// gcc 13, 14 and 15 accept this file; Clang answers the other way for each
// of these (see builtin_constant_p_front_end, whose answers CBMC's Clang mode
// gives), so the assertions are for GCC only.
static int sv;
int j;
unsigned u;

int main()
{
#ifndef __clang__
  // GCC uses algebraic identities, but does not fold the comparison of the
  // addresses of distinct objects
  _Static_assert(__builtin_constant_p(j + 1 > j), "j + 1 > j");
  _Static_assert(__builtin_constant_p((j | 1) != 0), "(j | 1) != 0");
  _Static_assert(__builtin_constant_p(u & ~u), "u & ~u");
  _Static_assert(!__builtin_constant_p(&sv != &j), "&sv != &j");
#endif
  return 0;
}
