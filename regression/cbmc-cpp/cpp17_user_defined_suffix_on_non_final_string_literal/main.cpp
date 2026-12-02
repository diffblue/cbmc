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
constexpr auto K =
  "a"_len
  "bc"_len;
constexpr auto N =
  "a"_len
  "bcd";
int main()
{
  __CPROVER_assert(K.n == 3 && K.first == 'a', "\"a\"_len \"bc\"_len");
  __CPROVER_assert(N.n == 4, "\"a\"_len \"bcd\"");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
