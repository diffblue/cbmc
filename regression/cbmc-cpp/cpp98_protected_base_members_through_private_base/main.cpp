// Through a protected base, the public and protected members of the base are
// protected members of the derived class; through a private base, private
// ones (the shape of libc++'s num_get, __num_get and __num_get_base).
struct base
{
  static int get(int x)
  {
    return x + 1;
  }
  int value() const
  {
    return 7;
  }
};
template <class C>
struct mid : protected base
{
  int from_mid() const
  {
    return get(0) + value();
  }
};
template <class C>
class top : private mid<C>
{
public:
  int f(int x) const
  {
    return this->get(x) + this->value() + this->from_mid();
  }
};

#ifdef OUTSIDE
int outside(const mid<char> &m)
{
  return m.value();
}
#endif

int main()
{
  top<char> t;
  __CPROVER_assert(t.f(1) == 17, "members of a protected base");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
