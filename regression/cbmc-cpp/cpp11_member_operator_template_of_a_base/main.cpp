// as Clara's ComposableParserImpl in Catch2's makeCommandLineParser
struct parser
{
  int n = 0;
};
template <typename Derived>
struct composable
{
  template <typename T>
  auto operator|(T const &other) const -> parser;
};
struct exe_name : composable<exe_name>
{
  int k = 1;
};
struct help : composable<help>
{
  int k = 2;
};
template <typename Derived>
template <typename T>
auto composable<Derived>::operator|(T const &other) const -> parser
{
  parser p;
  p.n = static_cast<const Derived &>(*this).k * 10 + other.k;
  return p;
}
int main()
{
  auto p = exe_name() | help();
  __CPROVER_assert(p.n == 12, "member operator template of a base");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
