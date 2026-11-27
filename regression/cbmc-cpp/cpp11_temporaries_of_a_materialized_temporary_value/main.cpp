#include <tuple>
extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  // the temporaries 1, 2 and 3 bound to forward_as_tuple's parameters live
  // until the end of the full-expression, which compares the tuples
  __CPROVER_assert(
    std::forward_as_tuple(1, 2) < std::forward_as_tuple(1, 3), "less");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
