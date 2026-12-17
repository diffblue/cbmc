// The hook h is declared but has no body. It is called in main so that its
// declaration is kept in the goto binary.
void h(const char *);

int f(int x)
{
  return x;
}

int main(void)
{
  int r = f(1);
  __CPROVER_assert(r == 1, "f returns its argument");
  h("main");
  return 0;
}
