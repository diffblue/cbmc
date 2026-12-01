// as CBMC's own expr_to_smt_conversion_test_environmentt
struct env
{
  static env make()
  {
    return {1, 2};
  }
  int a;
  int b;

private:
  // defaulted on its first declaration: not user-provided
  env() = default;
};

struct deleted_default
{
  deleted_default() = delete;
  int c;
};

int main()
{
  env e = env::make();
  deleted_default d{3};
  __CPROVER_assert(e.a == 1 && e.b == 2, "aggregate");
  __CPROVER_assert(d.c == 3, "aggregate with a deleted constructor");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
