// Every context that requires a member class of a class template
// specialization to be complete instantiates its definition.
template <class T, int N>
struct O
{
  struct M
  {
    T a[N];
    typedef T type;
    static const int k = N;
    int size() const
    {
      return int(sizeof(a));
    }
  };
};

template <class T>
struct P
{
  struct A
  {
    T x;
  };
  struct B
  {
    T y;
  };
  struct D : A, B
  {
    T z;
  };
};

template <class T>
struct Q
{
  struct M
  {
    T v;
  };
  M m;
  T after;
};

extern int destroyed;

template <class T>
struct R
{
  struct M
  {
    int n;
    M(int v) : n(v + 1)
    {
    }
  };
  struct E
  {
    int n = 3;
    ~E()
    {
      ++destroyed;
    }
  };
};

int destroyed = 0;

int by_value(O<char, 11>::M m)
{
  return m.size();
}
O<char, 12>::M returned()
{
  return O<char, 12>::M{};
}
int converted(R<int>::M m)
{
  return m.n;
}
R<long>::E *make_e();

alignas(8) char buf[64];

int main()
{
  O<char, 1>::M m1;
  __CPROVER_assert(sizeof(m1) == 1, "object definition");
  __CPROVER_assert(sizeof(O<char, 2>::M) == 2, "sizeof");
  __CPROVER_assert(alignof(O<int, 3>::M) == 4, "alignof");
  O<char, 4>::M *p4 = reinterpret_cast<O<char, 4>::M *>(buf);
  __CPROVER_assert((char *)(p4 + 1) - buf == 4, "pointer arithmetic");
  O<char, 5>::M *p5 = reinterpret_cast<O<char, 5>::M *>(buf);
  __CPROVER_assert((char *)&p5[2] - buf == 10, "subscript");
  O<char, 6>::M *p6 = reinterpret_cast<O<char, 6>::M *>(buf);
  p6->a[5] = 42;
  __CPROVER_assert(buf[5] == 42, "member access through a pointer");
  O<char, 7>::M *p7 = new O<char, 7>::M;
  p7->a[6] = 7; // in bounds only if the object has the size of M
  __CPROVER_assert(p7->a[6] == 7, "new");
  P<int>::D *pd = reinterpret_cast<P<int>::D *>(buf);
  P<int>::B *pb = pd;
  __CPROVER_assert((char *)pb - (char *)pd == 4, "derived-to-base conversion");
  P<short>::B *pb2 = reinterpret_cast<P<short>::B *>(buf + 2);
  P<short>::D *pd2 = static_cast<P<short>::D *>(pb2);
  __CPROVER_assert((char *)pd2 == buf, "base-to-derived conversion");
  O<char, 9>::M a9[3];
  __CPROVER_assert(sizeof(a9) == 27, "array");
  O<char, 11>::M m11;
  __CPROVER_assert(by_value(m11) == 11, "parameter");
  __CPROVER_assert(sizeof(returned()) == 12, "return type");
  __CPROVER_assert(O<char, 13>::M::k == 13, "qualified name");
  O<char, 14>::M::type t14 = 'x';
  __CPROVER_assert(t14 == 'x', "member type");
  __CPROVER_assert(sizeof(Q<long>) == 16, "data member of the class");
  __CPROVER_assert(converted(5) == 6, "converting constructor");
  R<long>::E *e = make_e();
  delete e;
  __CPROVER_assert(destroyed == 1, "delete");
  int caught = 0;
  try
  {
    throw O<char, 15>::M{};
  }
  catch(O<char, 15>::M &m)
  {
    caught = m.size();
  }
  __CPROVER_assert(caught == 15, "throw");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}

R<long>::E *make_e()
{
  return new R<long>::E;
}
