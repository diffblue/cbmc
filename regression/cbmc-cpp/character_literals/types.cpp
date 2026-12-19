// An ordinary character literal has type char, and u, U and L ones have the
// types char16_t, char32_t and wchar_t (C++11 [lex.ccon]/1-2), which overload
// resolution distinguishes.
int f(char)
{
  return 1;
}
int f(int)
{
  return 2;
}
int f(wchar_t)
{
  return 5;
}
#ifndef _MSC_VER
// CBMC's Visual Studio mode takes char16_t and char32_t to be typedefs, and
// there, wchar_t has the same width and signedness as char16_t.
int f(char16_t)
{
  return 3;
}
int f(char32_t)
{
  return 4;
}
#endif

int main()
{
  __CPROVER_assert(sizeof('a') == 1, "'a' is a char");
  __CPROVER_assert(f('a') == 1, "f('a') calls f(char)");
  __CPROVER_assert(f(L'a') == 5, "f(L'a') calls f(wchar_t)");
  __CPROVER_assert(sizeof(u'a') == 2, "u'a' has 16 bits");
  __CPROVER_assert(sizeof(U'a') == 4, "U'a' has 32 bits");
  __CPROVER_assert(u'\xffff' > 0, "char16_t is unsigned");
  __CPROVER_assert(U'\xffffffff' > 0, "char32_t is unsigned");
#ifndef _MSC_VER
  __CPROVER_assert(f(u'a') == 3, "f(u'a') calls f(char16_t)");
  __CPROVER_assert(f(U'a') == 4, "f(U'a') calls f(char32_t)");
#endif
  return 0;
}
