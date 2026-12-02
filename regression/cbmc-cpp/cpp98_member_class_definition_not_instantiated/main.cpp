// Instantiating a class template does not instantiate the definitions of its
// member classes, and naming X<int> * needs no complete X<int>.
template <class T>
struct outer
{
  struct member
  {
    typename T::type x; // ill-formed for T = int, but never instantiated
  };
  int value = 4;
};

template <class T>
struct incomplete_use
{
  typename T::type y; // ill-formed for T = int
};

int main()
{
  outer<int> o;
  incomplete_use<int> *p = nullptr;
  __CPROVER_assert(o.value == 4, "outer<int> without outer<int>::member");
  __CPROVER_assert(p == nullptr, "pointer to an uninstantiated specialization");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
