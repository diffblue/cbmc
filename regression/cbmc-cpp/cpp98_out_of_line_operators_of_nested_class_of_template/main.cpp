// Out-of-line definitions of operators and a conversion function of a nested
// class of a class template.
template <class T>
struct Outer
{
  struct Nested
  {
    int operator()(int x);
    operator int();
    int operator+(int x);
  };
};
template <class T>
int Outer<T>::Nested::operator()(int x)
{
  return x + 1;
}
template <class T>
Outer<T>::Nested::operator int()
{
  return 42;
}
template <class T>
int Outer<T>::Nested::operator+(int x)
{
  return x * 2;
}
template <class T>
struct Outer3
{
  template <class U>
  struct Inner
  {
    int operator()(int x);
  };
};
template <class T>
template <class U>
int Outer3<T>::Inner<U>::operator()(int x)
{
  return x + 3;
}
int main()
{
  Outer<int>::Nested n;
  __CPROVER_assert(n(3) == 4, "operator() defined out of line");
  int i = n;
  __CPROVER_assert(i == 42, "conversion function defined out of line");
  __CPROVER_assert((n + 5) == 10, "operator+ defined out of line");
  Outer3<int>::Inner<char> k;
  __CPROVER_assert(k(3) == 6, "operator() of a member class template");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
