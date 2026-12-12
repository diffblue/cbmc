struct plan
{
  const char *name;
  int limit;
};

int main()
{
  static const struct plan plans[] = {{"basic", 10}, {"pro", 100}};
  const struct plan *p = &plans[1]; // address of a static, untracked
  int limit;
  if(p->limit > 0)
    limit = p->limit;
  return limit; // initialized, as plans[1].limit is positive
}
