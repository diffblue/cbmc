// f has no body.  Symbolic execution adds the assertion that the call reaches
// no body; the results name it main.no-body.f.
int g;
void f(int *p);
int main(void)
{
  g = 0;
  f(&g);
  __CPROVER_assert(g == 0, "g is 0");
  return 0;
}
