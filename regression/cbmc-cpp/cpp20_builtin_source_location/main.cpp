#include <source_location>
extern "C" void __CPROVER_assert(bool, const char *);
int f(std::source_location l = std::source_location::current())
{
  return l.line();
}
int main()
{
  std::source_location l = std::source_location::current();
  __CPROVER_assert(l.line() == 9, "line of the call");
  __CPROVER_assert(l.file_name()[0] != 0, "file name");
  __CPROVER_assert(l.function_name() != nullptr, "function name");
  __CPROVER_assert(f() == 13, "line of the call using the default argument");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
