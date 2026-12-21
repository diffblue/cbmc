// A class template declared in an inline namespace and then defined with a
// qualified name from the enclosing namespace ([class.pre]/3), as libstdc++
// does for classes in the inline namespace __cxx11.
namespace outer
{
inline namespace inner
{
template <typename T>
class Foo;
}
template <typename T>
class inner::Foo
{
public:
  typedef T value_type;
  T val;
};
} // namespace outer

int main()
{
  outer::Foo<int> f;
  f.val = 42;
  outer::inner::Foo<char> g;
  g.val = 'x';
  return 0;
}
