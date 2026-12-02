// The alias's non-type parameter cannot be deduced from the constructor.
template <class T, int N>
struct Arr
{
  T v;
  Arr(T x) : v(x + N)
  {
  }
};
template <int N>
using Ints = Arr<int, N>;
int main()
{
  Ints r(4);
  return r.v;
}
