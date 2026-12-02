// Out-of-line definitions of destructors, operators and conversion functions
// of classes nested in templates and of member templates of a class.
int dtor_count = 0;
template <class T>
struct Outer
{
  template <class U>
  struct Inner
  {
    ~Inner();
    operator long();
    int operator()(int);
    int operator()(char *);
  };
  struct M
  {
    struct D
    {
      int operator[](int);
    };
  };
};
template <class T>
template <class U>
Outer<T>::Inner<U>::~Inner()
{
  ++dtor_count;
}
template <class T>
template <class U>
Outer<T>::Inner<U>::operator long()
{
  return sizeof(T) + sizeof(U);
}
template <class T>
template <class U>
int Outer<T>::Inner<U>::operator()(char *)
{
  return 2;
}
template <class T>
template <class U>
int Outer<T>::Inner<U>::operator()(int)
{
  return 1;
}
template <class T>
int Outer<T>::M::D::operator[](int i)
{
  return i * 3;
}
struct A
{
  template <class U>
  int operator()(U x);
  template <class U>
  struct In
  {
    int operator()(int x);
  };
};
template <class U>
int A::operator()(U x)
{
  return (int)x + 1;
}
template <class U>
int A::In<U>::operator()(int x)
{
  return x + (int)sizeof(U);
}
int main()
{
  {
    Outer<int>::Inner<char> k;
    long l = k;
    __CPROVER_assert(l == 5, "conversion function of a member class template");
    __CPROVER_assert(k(0) == 1 && k((char *)0) == 2, "overloaded operator()");
  }
  __CPROVER_assert(dtor_count == 1, "destructor of a member class template");
  Outer<int>::M::D d;
  __CPROVER_assert(d[2] == 6, "operator of a doubly nested class");
  A a;
  __CPROVER_assert(a(2) == 3, "member template operator() of a class");
  A::In<short> p;
  __CPROVER_assert(p(1) == 3, "operator() of a nested class template");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
