// N5008 [basic.scope.class]/1 + [dcl.fct]/1: for a member declared
// outside its class -- here the explicit-specialization DECLARATION
// `template <> void messages<char>::do_close(catalog) const;`
// (libstdc++'s <locale>/<regex> shape) -- names after the
// declarator-id are looked up in the member's class, including
// inherited members ([class.member.lookup]).  Looking `catalog` up at
// namespace scope instead would miss the class typedef and turn the
// declaration into a void variable with a parenthesized initializer
// ([dcl.ambig.res]/1).  A trailing cv-qualifier also forces the function
// interpretation outright ([dcl.fct]/1: only function declarators
// carry one).
extern "C" void __CPROVER_assert(bool, const char *);
struct messages_base
{
  typedef int catalog;
};
template <typename>
struct messages : messages_base
{
  void do_close(catalog) const;
};
template <>
void messages<char>::do_close(catalog) const;
int main()
{
  __CPROVER_assert(sizeof(messages_base::catalog) == sizeof(int), "converts");
  return 0;
}
