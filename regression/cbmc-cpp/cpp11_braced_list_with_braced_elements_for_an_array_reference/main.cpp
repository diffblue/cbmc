struct nv
{
  const char *n;
  unsigned long l;
};

unsigned long sum(nv (&&a)[4])
{
  return a[1].l + a[3].l;
}

template <class T, unsigned long N>
unsigned long deduced(T (&&a)[N])
{
  return N + a[1].l + a[2].l;
}

nv make(unsigned long l)
{
  return {"x", l};
}

int main()
{
  __CPROVER_assert(sum({make(1), make(2), {}, {}}) == 2, "non-template");
  __CPROVER_assert(deduced({make(1), make(2), {}, {"y", 5}}) == 6, "deduced");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
