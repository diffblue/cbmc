// [over.match.class.deduct]/5, [over.match.copy]/1.1: in copy-initialization
// the guide formed from an explicit constructor is not a candidate, so
// `E e = 1;' has no viable guide and is ill-formed; in the
// direct-initialization `E d(1);' it is a candidate and deduces E<int>
template <class T>
struct E
{
  T v;
  explicit E(T t) : v(t)
  {
  }
};
int main()
{
  E d(1);
  E e = 1;
  return d.v + e.v;
}
