// The out-of-line definition of a member of a partial specialization defines
// that member, not the primary template's member of the same name.
template <class T>
struct st
{
  static int f();
};
template <class T>
struct st<T *>
{
  static int f();
};
template <class T>
int st<T>::f()
{
  return 1;
}
template <class T>
int st<T *>::f()
{
  return 2;
}
int main()
{
  __CPROVER_assert(st<int *>::f() == 2, "partial specialization's member");
  __CPROVER_assert(st<int>::f() == 1, "primary's member");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
