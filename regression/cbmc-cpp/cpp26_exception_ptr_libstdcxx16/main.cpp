#include <exception>
extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  // libstdc++ 16 defines these members with an `if consteval' branch that
  // calls __builtin_eh_ptr_adjust_ref
  std::exception_ptr p;
  std::exception_ptr q = p;
  __CPROVER_assert(q == p && q == nullptr, "copied");
  q = p;
  __CPROVER_assert(!q, "assigned");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
