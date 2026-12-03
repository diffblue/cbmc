// The ud-suffixes of concatenated string literals must be the same.
unsigned long operator""_x(const char *, unsigned long n)
{
  return n;
}
unsigned long operator""_y(const char *, unsigned long n)
{
  return n;
}
int main()
{
  return (int)("a"_x "b"_y);
}
