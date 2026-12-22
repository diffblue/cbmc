// N5008 [over.match.class.deduct]/3-4: class template argument deduction
// for an alias template deduces T as int.
template <class T, class U>
struct P
{
  T a;
  U b;
};
template <class T>
using same = P<T, T>;
int main()
{
  same s{1, 2};
  return s.a == 1 ? 0 : 1;
}
