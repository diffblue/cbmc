// The definition of outer<int>::member is instantiated where an object of
// it is defined; it is ill-formed for T = int.
template <class T>
struct outer
{
  struct member
  {
    typename T::type x;
  };
  int value = 4;
};

int main()
{
  outer<int>::member *p = nullptr;
  outer<int>::member m;
  __CPROVER_assert(p == nullptr, "ill-formed");
  return 0;
}
