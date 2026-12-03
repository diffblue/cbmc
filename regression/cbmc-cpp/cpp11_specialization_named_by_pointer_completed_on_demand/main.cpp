// A class template specialization that is only named by pointer and
// reference declarations is instantiated at its first use that requires it
// to be complete.
int destroyed = 0;

template <class T, int N>
struct S
{
  T a[N];
  int size() const
  {
    return int(sizeof(a));
  }
  explicit operator bool() const
  {
    return N > 0;
  }
};

template <class T, int N>
struct V
{
  T a[N];
  ~V()
  {
    ++destroyed;
  }
};

template <class T>
struct A
{
  T x;
};
template <class T>
struct B
{
  T y;
};
template <class T>
struct D : A<T>, B<T>
{
  T z;
};

typedef B<long> *P_B_long_;
typedef B<short> *P_B_short_;
typedef D<int> *P_D_int_;
typedef D<long> *P_D_long_;
typedef S<char, 12> *P_S_char__12_;
typedef S<char, 14> *P_S_char__14_;
typedef S<char, 15> *P_S_char__15_;
typedef S<char, 16> *P_S_char__16_;
typedef S<char, 17> *P_S_char__17_;
typedef S<char, 18> *P_S_char__18_;
typedef S<char, 19> *P_S_char__19_;
typedef S<char, 1> *P_S_char__1_;
typedef S<char, 2> *P_S_char__2_;
typedef S<char, 3> *P_S_char__3_;
typedef S<char, 4> *P_S_char__4_;
typedef S<char, 5> *P_S_char__5_;
typedef S<char, 6> *P_S_char__6_;
typedef S<char, 8> *P_S_char__8_;
typedef S<char, 9> *P_S_char__9_;

alignas(8) char buf[64];

S<char, 1> *ns1 = reinterpret_cast<P_S_char__1_>(buf);
S<char, 2> &nr2 = *reinterpret_cast<P_S_char__2_>(buf);

int by_value(S<char, 12> s)
{
  return s.size();
}
int by_reference(const S<char, 19> &s)
{
  return s.size();
}
V<char, 7> *make_v();

int main()
{
  __CPROVER_assert((char *)(ns1 + 1) - buf == 1, "namespace-scope pointer");
  __CPROVER_assert(nr2.size() == 2, "namespace-scope reference");
  S<char, 3> *p3 = reinterpret_cast<P_S_char__3_>(buf);
  __CPROVER_assert((char *)(p3 + 1) - buf == 3, "pointer arithmetic");
  S<char, 4> *p4 = reinterpret_cast<P_S_char__4_>(buf);
  __CPROVER_assert((char *)&p4[2] - buf == 8, "subscript");
  S<char, 5> *p5 = reinterpret_cast<P_S_char__5_>(buf);
  p5->a[4] = 42;
  __CPROVER_assert(buf[4] == 42, "member access");
  S<char, 6> *p6 = reinterpret_cast<P_S_char__6_>(buf);
  __CPROVER_assert(p6->size() == 6, "member function call");
  S<char, 8> *p8 = reinterpret_cast<P_S_char__8_>(buf);
  S<char, 8> c8 = *p8;
  __CPROVER_assert(sizeof(c8) == 8, "copy of the pointee");
  S<char, 9> *p9 = reinterpret_cast<P_S_char__9_>(buf);
  __CPROVER_assert(sizeof(*p9) == 9, "sizeof");
  V<char, 7> *v = make_v();
  delete v;
  __CPROVER_assert(destroyed == 1, "delete");
  D<int> *pd = reinterpret_cast<P_D_int_>(buf);
  B<int> *pb = pd;
  __CPROVER_assert((char *)pb - (char *)pd == 4, "derived-to-base");
  B<short> *pb2 = reinterpret_cast<P_B_short_>(buf + 2);
  D<short> *pd2 = static_cast<D<short> *>(pb2);
  __CPROVER_assert((char *)pd2 == buf, "base-to-derived");
  D<long> *pd3 = reinterpret_cast<P_D_long_>(buf);
  B<long> *pb3 = reinterpret_cast<P_B_long_>(buf + 8);
  __CPROVER_assert(pd3 == pb3, "comparison through the base");
  S<char, 12> *p12 = reinterpret_cast<P_S_char__12_>(buf);
  __CPROVER_assert(by_value(*p12) == 12, "argument by value");
  S<char, 19> *p19 = reinterpret_cast<P_S_char__19_>(buf);
  __CPROVER_assert(by_reference(*p19) == 19, "argument by reference");
  S<char, 14> *p14 = reinterpret_cast<P_S_char__14_>(buf);
  S<char, 14> *q14 = p14 + 2;
  *q14 = *p14;
  __CPROVER_assert(q14 - p14 == 2, "pointer difference");
  S<char, 15> *p15 = reinterpret_cast<P_S_char__15_>(buf);
  ++p15;
  p15 += 1;
  __CPROVER_assert((char *)p15 - buf == 30, "increment");
  S<char, 16> *p16 = reinterpret_cast<P_S_char__16_>(buf);
  __CPROVER_assert(bool(*p16), "conversion function");
  S<char, 17> &r17 = *reinterpret_cast<P_S_char__17_>(buf);
  __CPROVER_assert(r17.size() == 17, "reference");
  S<char, 18> *p18 = reinterpret_cast<P_S_char__18_>(buf);
  int caught = 0;
  try
  {
    throw *p18;
  }
  catch(const S<char, 18> &s)
  {
    caught = s.size();
  }
  __CPROVER_assert(caught == 18, "throw");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}

V<char, 7> *make_v()
{
  return new V<char, 7>;
}
