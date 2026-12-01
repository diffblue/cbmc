// as smt2_tokenizert::tokent in CBMC's own smt2_tokenizer unit test
struct tok
{
  using kindt = enum { NONE, OPEN, CLOSE };
  kindt kind = NONE;
  operator kindt() const
  {
    return kind;
  }
};
template <typename L, typename R>
bool compare_equal(const L &l, const R &r)
{
  return l == r;
}
int main()
{
  tok t;
  t.kind = tok::OPEN;
  bool direct = t == tok::OPEN;
  bool via_template = compare_equal(t, tok::OPEN);
  __CPROVER_assert(direct && via_template, "compared");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
