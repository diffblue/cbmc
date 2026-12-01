// A union is a class: its member operator functions are candidates for the
// operators applied to it, and a call of a union object calls its operator().
union U
{
  int i;
  float f;
  bool operator==(const U &o) const
  {
    return i == o.i;
  }
  int operator[](int k) const
  {
    return i + k;
  }
  int operator()(int k) const
  {
    return i * k;
  }
  U &operator+=(int k)
  {
    i += k;
    return *this;
  }
  int operator-() const
  {
    return -i;
  }
};

// the shape of libstdc++'s _Node_handle_common::_Optional_alloc
template <class V>
class common
{
  union optional_alloc
  {
    optional_alloc() : a{7}
    {
    }
    int a;
    int &operator*()
    {
      return a;
    }
  };
  optional_alloc alloc;
  template <class K>
  friend class tree;
};
template <class V>
class handle : public common<V>
{
};
template <class K>
class tree
{
public:
  int get(handle<K> &h)
  {
    return *h.alloc;
  }
};

int main()
{
  U a, b;
  a.i = 3;
  b.i = 3;
  __CPROVER_assert(a == b, "operator==");
  __CPROVER_assert(a[2] == 5, "operator[]");
  __CPROVER_assert(a(2) == 6, "operator()");
  a += 1;
  __CPROVER_assert(a.i == 4, "operator+=");
  __CPROVER_assert(-a == -4, "unary operator-");
  handle<int> h;
  tree<int> t;
  __CPROVER_assert(t.get(h) == 7, "unary operator*");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
