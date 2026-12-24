// C++11 std::function basic usage, multi-argument.
//
// Multi-argument std::function construction resolves the converting
// constructor (without it, any assertion would hold VACUOUSLY) and wires
// up the handler pointers _M_invoker / _M_manager, which operator() calls
// through.  This exercises the _Function_handler<R(A...), F> pack shape;
// partial-specialization pack deduction is tested by
// cpp11_partial_spec_pack_after_fixed.
//
// Non-vacuous: assertion.2 is deliberately wrong and MUST FAIL.
#include <functional>

int add(int a, int b)
{
  return a + b;
}

int main()
{
  std::function<int(int, int)> f = add;
  int r = f(3, 4);
  __CPROVER_assert(r == 7, "multi-arg function call");
  __CPROVER_assert(r == 8, "WRONG must FAIL");
  return 0;
}
