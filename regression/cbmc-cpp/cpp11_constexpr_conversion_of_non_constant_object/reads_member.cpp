// Ill-formed: the constexpr member function reads a member of a function
// parameter, which is not usable in constant expressions.
struct S
{
  int x;
  constexpr int get() const
  {
    return x;
  }
};
int h(S s)
{
  static_assert(s.get() == 0, "reads a member of a parameter");
  return 0;
}
int main()
{
  return h(S{0});
}
