// N5008 [temp.friend]/1: `template <typename F> friend int peek(const loc
// &)' introduces the function template peek (no earlier declaration) and
// befriends all its specializations; the definition after the class reads
// the private member.  This is the shape of libstdc++'s __try_use_facet
// friend of std::locale, as seen in output preprocessed with `g++ -E -P',
// which has no system-header markers.
extern "C" void __CPROVER_assert(bool, const char *);
struct loc
{
  loc() : impl(42)
  {
  }

private:
  int impl;
  // N5008 [temp.friend]/1: every specialization of peek is a friend
  template <typename F>
  friend int peek(const loc &l);
};
template <typename F>
int peek(const loc &l)
{
  return l.impl;
}
int main()
{
  loc l;
  __CPROVER_assert(peek<char>(l) == 42, "friend function template has access");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
