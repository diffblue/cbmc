// An explicit specialization is a class, not a template: the definitions of
// its member classes are not instantiated on demand, and this one is
// ill-formed.
template <class T>
struct outer
{
  struct member
  {
    T x;
  };
};

template <>
struct outer<char>
{
  struct member
  {
    no_such_type x;
  };
  int value = 4;
};

int main()
{
  outer<char> o;
  __CPROVER_assert(o.value == 4, "ill-formed");
  return 0;
}
