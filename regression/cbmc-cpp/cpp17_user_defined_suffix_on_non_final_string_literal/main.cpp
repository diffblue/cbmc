// In a concatenation of string literals, the ud-suffix may be on any of them.
struct L
{
  unsigned long n;
  char first;
};
constexpr L operator""_len(const char *s, unsigned long n)
{
  return {n, s[0]};
}
constexpr unsigned long operator""_wlen(const wchar_t *, unsigned long n)
{
  return n;
}
constexpr auto K =
  "a"_len
  "bc"_len;
constexpr auto N =
  "a"_len
  "bcd";
constexpr auto M =
  "x"
  "yz"_len
  "w";
constexpr auto R = R"(ab)"_len
                   "c";
constexpr auto W =
  L"ab"_wlen
  L"c";
int main()
{
  __CPROVER_assert(K.n == 3 && K.first == 'a', "\"a\"_len \"bc\"_len");
  __CPROVER_assert(N.n == 4, "\"a\"_len \"bcd\"");
  __CPROVER_assert(M.n == 4 && M.first == 'x', "suffix on a middle literal");
  __CPROVER_assert(R.n == 3 && R.first == 'a', "raw string literal");
  __CPROVER_assert(W == 3, "wide string literal: code units");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
