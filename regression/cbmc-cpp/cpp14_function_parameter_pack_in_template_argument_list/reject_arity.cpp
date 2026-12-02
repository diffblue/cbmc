// Three elements of a function parameter pack expanded into the template
// argument list of a template with two parameters: no viable function.
template <class A, class B>
int two()
{
  return 2;
}

template <class... Vs>
int expand(Vs... vs)
{
  return two<decltype(vs)...>();
}

int main()
{
  int r = expand(1, 2, 3);
  __CPROVER_assert(r == 2, "ill-formed");
  return 0;
}
