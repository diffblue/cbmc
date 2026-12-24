// A function body from a header in an `include' directory that cannot be
// type-checked is an error, as anywhere else; it is not dropped in favour of
// a bodyless function.
extern "C" void __CPROVER_assert(bool, const char *);
// the path contains "/include/", as library paths do
#include "../library_models/include/cpp11_ill_formed_header_body_is_an_error.hpp"
int main()
{
  __CPROVER_assert(good_fn(1) == 2, "good");
  int r = bad_fn(1);
  __CPROVER_assert(r == 2, "bad_fn");
  return 0;
}
