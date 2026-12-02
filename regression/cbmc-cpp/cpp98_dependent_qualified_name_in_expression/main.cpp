// Without typename a dependent qualified name in a cast or at the start of a
// block-scope statement is an expression, except for the current
// instantiation.
template <class T>
struct tdata
{
  static const int type = 5;
};
template <class T>
struct tbase
{
  typedef int type;
};
template <class T>
int sub(T y)
{
  return (tdata<T>::type) - y; // a difference
}
template <class T>
int cast(T y)
{
  return (typename tbase<T>::type) - y; // a cast
}
template <class T>
struct A
{
  typedef long type;
  long in_class(T x)
  {
    return (A<T>::type) - x; // the current instantiation: a cast
  }
  long out_of_line(T x);
};
template <class T>
long A<T>::out_of_line(T x)
{
  return (A<T>::type) - x;
}
template <class T>
int mul(T i)
{
  tdata<T>::type *i;              // a multiplication
  typename tbase<T>::type *p = 0; // a declaration
  return p == 0;
}
int main()
{
  __CPROVER_assert(sub(1) == 4, "difference");
  __CPROVER_assert(cast(1) == -1, "cast with typename");
  A<int> a;
  __CPROVER_assert(a.in_class(2) == -2, "current instantiation in the class");
  __CPROVER_assert(a.out_of_line(3) == -3, "current instantiation out of line");
  __CPROVER_assert(mul(1) == 1, "block-scope statements");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
