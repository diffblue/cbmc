// Calling std::erase_if (which returns vector::size_type) and discarding the
// result must not affect the type of the *following* statement.
//
// std::erase_if is a system-header function template.  Its body is converted
// while main is being converted (a nested function conversion), with the
// type-checker's current return type set to the callee's return type (here
// vector<int>::size_type).  main's subsequent `return 0;` must be converted
// against main's own return type (N5008 [stmt.return]/2 converts the operand to
// the *enclosing* function's return type), also when the conversion of
// erase_if's body throws and a system-header guard catches the exception.
// Otherwise `0` becomes a 64-bit size_t while main's return slot is a 32-bit
// int, a type-inconsistent assignment that trips the symbolic-execution
// invariant lhs.type() == rhs.type().
//
// This test must complete normally without an invariant violation.
// (std::erase_if's functional effect on the vector is exercised by
// cpp20_vector_erase_if; here the call's effect is intentionally not asserted.)
#include <vector>

int main()
{
  std::vector<int> v;
  v.push_back(1);
  std::erase_if(v, [](int x) { return x == 2; });
  return 0;
}
