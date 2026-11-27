int add(int a, int b)
{
  return a + b;
}

union storage
{
  void *object;
  char pod[16];
};

struct bound
{
  int (*f)(int, int);
  int k;
};

int call_it(const union storage *d, int a)
{
  const struct bound *p = (const struct bound *)(const void *)d->pod;
  return p->f(a, p->k);
}

int main()
{
  // call_it's address is taken, so it is a possible target of p->f
  int (*volatile keep)(const union storage *, int) = call_it;
  struct bound b = {add, 10};
  union storage d;
  // stores b into d's bytes: d holds a struct bound, which is no member of
  // union storage
  *(struct bound *)(void *)d.pod = b;
  __CPROVER_assert(call_it(&d, 4) == 14, "stored in place");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
