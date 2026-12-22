#include <assert.h>

// Regression test for #5207: a function hidden via __CPROVER_HIDE must keep its
// body hidden in traces, while its function-call and matching function-return
// events carry the same hidden flag, so a trace consumer can ignore internal
// steps yet still pair calls with returns. The call and return of
// hidden_helper (hidden callee, visible caller) are visible; those of
// nested_hidden (hidden callee, hidden caller) are hidden. The assignments of
// the arguments to the parameters have the hidden flag of the call.
int nested_hidden(int v)
{
__CPROVER_HIDE:;
  return v + 1;
}

int hidden_helper(int *p)
{
__CPROVER_HIDE:;
  *p = nested_hidden(0); // internal step: must remain hidden
  return *p;
}

int main()
{
  int x = 0;
  int r = hidden_helper(&x);
  assert(r == 0); // fails, producing a trace through hidden_helper
}
