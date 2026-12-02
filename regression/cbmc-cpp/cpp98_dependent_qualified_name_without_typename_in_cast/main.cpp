// Without `typename', tbase<T>::type is no type in a template, so
// instantiating f<int> with a member type `type' is ill-formed.
template <class T>
struct tbase
{
  typedef int type;
};
template <class T>
int f(T y)
{
  return (tbase<T>::type) - y;
}
int main()
{
  int r = f(1);
  __CPROVER_assert(r == -1, "accepted as a cast of -y (must be rejected)");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
