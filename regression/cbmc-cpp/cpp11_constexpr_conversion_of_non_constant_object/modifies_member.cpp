// Ill-formed: the constexpr member function modifies an object whose lifetime
// did not begin within the evaluation.
struct S
{
  int x;
  constexpr int set()
  {
    x = 1;
    return 1;
  }
};
int h(S s)
{
  static_assert(s.set() == 1, "modifies a member of a parameter");
  return 0;
}
int main()
{
  return h(S{0});
}
