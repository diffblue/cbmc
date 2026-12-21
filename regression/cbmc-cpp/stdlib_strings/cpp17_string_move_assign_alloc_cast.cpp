// Move-assigning a std::string from a temporary reaches libstdc++'s
// allocator-propagation helpers, which access the string's EBO
// allocator base through a reinterpreted pointer
// ((__new_allocator<char> *)&s).  That dereference at offset 0 denotes the
// allocator base subobject of the string, not a struct value conversion of
// the whole basic_string.  The allocator is stateless, so the assertion
// alone does not show a lost constraint; the desc also forbids
// "warning: ignoring" (an unconverted typecast in the bit-blaster).
// Found by the trim_from_last_delimiter unit proof's soundness gate.
// g++/clang++ accept and verify at runtime.
#include <string>
extern "C" void __CPROVER_assert(bool, const char *);

int main()
{
  std::string s = "x.y";
  std::string result;
  result = s.substr(0, 1); // move-assignment from a temporary
  __CPROVER_assert(result == "x", "assigned prefix");
  return 0;
}
