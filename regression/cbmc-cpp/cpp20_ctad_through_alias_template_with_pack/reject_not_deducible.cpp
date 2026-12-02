// The arguments of PP are not deducible from P<int, double>.
template <class T, class U>
struct P
{
  T a;
  U b;
  P(T x, U y) : a(x), b(y)
  {
  }
};
template <class T>
using PP = P<T, T>;
int main()
{
  PP p(1, 2.5);
  return p.a;
}
