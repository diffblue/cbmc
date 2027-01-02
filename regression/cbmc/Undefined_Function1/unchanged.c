// f has no body.  cbmc assumes that the call changes nothing but its return
// value, so the assertion holds only because the body of f is missing.
int g;
void f(int *p);
int main(void)
{
  g = 0;
  f(&g);
  __CPROVER_assert(g == 0, "g is 0");
  return 0;
}
