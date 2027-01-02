// Calls of functions without a body, for which symbolic execution adds the
// assertion that the callee has no body: one whose result an assertion
// depends on, one in a function that main calls before an assertion, and one
// after the last assertion.
int compute(int i, int j);
void update(int *p);
void notify(int *p);

int g(int x)
{
  int y = x;
  update(&y);
  return y;
}

int main()
{
  int i = compute(1, 2);
  __CPROVER_assert(i == 1, "i is 1");
  int x;
  int r = g(x);
  __CPROVER_assert(r != 0, "r is not 0");
  notify(&x);
  return 0;
}
