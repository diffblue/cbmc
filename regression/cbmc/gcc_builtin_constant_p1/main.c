#include <assert.h>

#ifdef __GNUC__
enum
{
  E1 = 1
} var;

struct whatnot
{
} whatnot_var;
#endif

int main()
{
  // this is gcc only

#ifdef __GNUC__
  // constant expressions are constant for every compiler
  assert(__builtin_constant_p("some string"));
  assert(__builtin_constant_p(1.0f));
  assert(__builtin_constant_p(E1));
  assert(__builtin_constant_p(__builtin_constant_p(var)));

  // GCC and Clang answer 0 for var, main, whatnot_var and &var without
  // optimisation, GCC 1 for j * 0, j - j and j ? 0ll : 0ll, Clang 0 (see
  // https://github.com/llvm/llvm-project/issues/55946), and with
  // optimisation the answers may change: CBMC allows either answer, see
  // regression/cbmc/builtin_constant_p_answers.
  int j;
  int r = __builtin_constant_p(j * 0);
  assert(r == 0 || r == 1);

  // side-effects are _not_ evaluated, and make the answer 0
  int i = 0;
  assert(!__builtin_constant_p(i++));
  assert(i == 0);
#endif
}
