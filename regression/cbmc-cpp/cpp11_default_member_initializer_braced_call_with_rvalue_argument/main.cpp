struct holder
{
  int k;
  explicit holder(int x) : k(x)
  {
  }
  holder(holder &&o) : k(o.k)
  {
  }
};

struct tag
{
  int v;
};

holder make(tag &&t)
{
  return holder{t.v};
}

struct env
{
  holder h{make(tag{3})};
};

int main()
{
  env e;
  holder local{make(tag{4})};
  __CPROVER_assert(e.h.k == 3 && local.k == 4, "constructed");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
