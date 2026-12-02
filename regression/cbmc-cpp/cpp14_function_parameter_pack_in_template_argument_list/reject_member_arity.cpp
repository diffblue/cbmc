// Three elements of a function parameter pack of a member function template
// expanded into the template argument list of a member template with two
// parameters: no viable function.
struct S
{
  template <class... Vs>
  static int expand(Vs... vs)
  {
    return two<decltype(vs)...>();
  }

private:
  template <class A, class B>
  static int two()
  {
    return 2;
  }
};

int main()
{
  int r = S::expand(1, 2, 3);
  __CPROVER_assert(r == 2, "ill-formed");
  return 0;
}
