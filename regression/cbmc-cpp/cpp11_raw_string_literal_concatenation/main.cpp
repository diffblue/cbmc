#include <cstddef>

template <typename C>
bool same(const C *s, const C *t)
{
  for(; *s == *t; ++s, ++t)
    if(*s == 0)
      return true;
  return false;
}

std::size_t operator""_len(const char *, std::size_t n)
{
  return n;
}

int main()
{
  const char *a = R"(a )"
                  R"(b)";
  __CPROVER_assert(same(a, "a b"), "raw then raw");
  __CPROVER_assert(
    R"(a )"
    R"(b)"_len == 3,
    "suffix after raw then raw");
  const char *b =
    "a"
    R"x(b")x";
  __CPROVER_assert(same(b, "ab\""), "plain then raw");
  const char *c = R"(1)"
                  "2"
                  R"-(3)-"
                  R"(4)";
  __CPROVER_assert(same(c, "1234"), "a chain");
  const char *d = R"(a)"
                  // a comment in between
                  R"(
b)";
  __CPROVER_assert(same(d, "a\nb"), "a new-line in the second one");
  const wchar_t *w =
    L"a"
    LR"(b)";
  __CPROVER_assert(same(w, L"ab"), "wide");
  __CPROVER_assert(
    sizeof(R"(a)"
           uR"(b)") == 3 * sizeof(char16_t),
    "char16_t prefix");
  __CPROVER_assert(
    sizeof(UR"(a)"
           R"(bc)") == 4 * sizeof(char32_t),
    "char32_t prefix");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
