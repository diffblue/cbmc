template <typename T>
T v = T();
template <>
const char *v<const char *> = "x";
template <typename T>
T f(T);
template <>
inline const char *f<const char *>(const char *s)
{
  return s + 1;
}
template <>
inline char *f<char *>(char *s)
{
  return s + 2;
}
template <typename T>
T &g(T &t)
{
  return t;
}
template <>
const int &g<const int>(const int &t)
{
  return t;
}
int main()
{
  const char *s = "abc";
  char buf[] = "abc";
  __CPROVER_assert(f(s) == s + 1, "f<const char *>");
  __CPROVER_assert(f(buf + 0) == buf + 2, "f<char *>");
  __CPROVER_assert(v<const char *>[0] == 'x', "v<const char *>");
  const int i = 3;
  __CPROVER_assert(&g(i) == &i, "g<const int>");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
