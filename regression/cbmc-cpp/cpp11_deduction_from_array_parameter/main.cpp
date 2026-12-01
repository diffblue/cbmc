// as Catch2's Session::run(int, CharT const *const argv[]) called by main
template <typename CharT>
int run(int argc, CharT const *const argv[])
{
  return argc + (argv[0][0] == 'x');
}

template <typename C>
int first(C p[])
{
  return p[0];
}

int main()
{
  char a[] = "x";
  char *argv[] = {a, nullptr};
  char **pv = argv;
  char *pa = a;
  __CPROVER_assert(run(1, pv) == 2, "qualification conversion");
  __CPROVER_assert(first(pa) == 'x', "pointer argument");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
