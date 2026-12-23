// std::function in C++17 mode, multi-argument.
//
// Constructing std::function<int(int, int)> from a function selects the
// partial specialization over a function type with a parameter pack and
// sets up the handler pointers _M_invoker / _M_manager of the
// _Function_handler<R(A...), F> instance, through which operator() forwards
// both arguments to add.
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
