// A ud-suffix directly follows the string literal; an identifier after
// whitespace is a separate token.
unsigned long operator""_x(const char *, unsigned long n)
{
  return n;
}
int main()
{
  return (int)("abc" _x);
}
