// Witness for errors in system headers that are reported without stopping
// the conversion: a recovery path that prints a diagnostic and continues
// leaves a HALF-type-checked body, which is then dropped ("inconsistent
// return ... body is dropped").  The program still verifies -- the dropped
// bodies havoc soundly -- but each drop is lost precision, and enough
// drops push BMC past practical time (the cpp11_regex_match shape).  This
// test pins the MINIMAL trigger (std::to_string over libstdc++ <string>)
// and fails while ANY such warning is emitted.
#include <string>
extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  std::string s = std::to_string(42);
  __CPROVER_assert(s.size() == 2, "to_string size");
  __CPROVER_assert(s[0] == '4' && s[1] == '2', "to_string digits");
  return 0;
}
