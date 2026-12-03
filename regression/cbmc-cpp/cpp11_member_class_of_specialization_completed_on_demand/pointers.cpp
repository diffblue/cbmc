// A member class of a class template specialization that is only named by
// pointer and reference declarations is instantiated at its first use that
// requires it to be complete.
int destroyed = 0;

template <class T, int N>
struct H
{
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
  struct V
  {
    T a[N];
    ~V()
    {
      ++destroyed;
    }
  };
};

template <class T>
struct G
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

typedef G<long>::B *P_B_long_;
typedef G<short>::B *P_B_short_;
typedef G<int>::D *P_D_int_;
typedef G<long>::D *P_D_long_;
typedef H<char, 12>::S *P_S_char__12_;
typedef H<char, 14>::S *P_S_char__14_;
typedef H<char, 15>::S *P_S_char__15_;
typedef H<char, 16>::S *P_S_char__16_;
typedef H<char, 17>::S *P_S_char__17_;
typedef H<char, 18>::S *P_S_char__18_;
typedef H<char, 19>::S *P_S_char__19_;
typedef H<char, 1>::S *P_S_char__1_;
typedef H<char, 2>::S *P_S_char__2_;
typedef H<char, 3>::S *P_S_char__3_;
typedef H<char, 4>::S *P_S_char__4_;
typedef H<char, 5>::S *P_S_char__5_;
typedef H<char, 6>::S *P_S_char__6_;
typedef H<char, 8>::S *P_S_char__8_;
typedef H<char, 9>::S *P_S_char__9_;

alignas(8) char buf[64];

H<char, 1>::S *ns1 = reinterpret_cast<P_S_char__1_>(buf);
H<char, 2>::S &nr2 = *reinterpret_cast<P_S_char__2_>(buf);

int by_value(H<char, 12>::S s)
{
  return s.size();
}
int by_reference(const H<char, 19>::S &s)
{
  return s.size();
}
H<char, 7>::V *make_v();

int main()
{
  __CPROVER_assert((char *)(ns1 + 1) - buf == 1, "namespace-scope pointer");
  __CPROVER_assert(nr2.size() == 2, "namespace-scope reference");
  H<char, 3>::S *p3 = reinterpret_cast<P_S_char__3_>(buf);
  __CPROVER_assert((char *)(p3 + 1) - buf == 3, "pointer arithmetic");
  H<char, 4>::S *p4 = reinterpret_cast<P_S_char__4_>(buf);
  __CPROVER_assert((char *)&p4[2] - buf == 8, "subscript");
  H<char, 5>::S *p5 = reinterpret_cast<P_S_char__5_>(buf);
  p5->a[4] = 42;
  __CPROVER_assert(buf[4] == 42, "member access");
  H<char, 6>::S *p6 = reinterpret_cast<P_S_char__6_>(buf);
  __CPROVER_assert(p6->size() == 6, "member function call");
  H<char, 8>::S *p8 = reinterpret_cast<P_S_char__8_>(buf);
  H<char, 8>::S c8 = *p8;
  __CPROVER_assert(sizeof(c8) == 8, "copy of the pointee");
  H<char, 9>::S *p9 = reinterpret_cast<P_S_char__9_>(buf);
  __CPROVER_assert(sizeof(*p9) == 9, "sizeof");
  H<char, 7>::V *v = make_v();
  delete v;
  __CPROVER_assert(destroyed == 1, "delete");
  G<int>::D *pd = reinterpret_cast<P_D_int_>(buf);
  G<int>::B *pb = pd;
  __CPROVER_assert((char *)pb - (char *)pd == 4, "derived-to-base");
  G<short>::B *pb2 = reinterpret_cast<P_B_short_>(buf + 2);
  G<short>::D *pd2 = static_cast<G<short>::D *>(pb2);
  __CPROVER_assert((char *)pd2 == buf, "base-to-derived");
  G<long>::D *pd3 = reinterpret_cast<P_D_long_>(buf);
  G<long>::B *pb3 = reinterpret_cast<P_B_long_>(buf + 8);
  __CPROVER_assert(pd3 == pb3, "comparison through the base");
  H<char, 12>::S *p12 = reinterpret_cast<P_S_char__12_>(buf);
  __CPROVER_assert(by_value(*p12) == 12, "argument by value");
  H<char, 19>::S *p19 = reinterpret_cast<P_S_char__19_>(buf);
  __CPROVER_assert(by_reference(*p19) == 19, "argument by reference");
  H<char, 14>::S *p14 = reinterpret_cast<P_S_char__14_>(buf);
  H<char, 14>::S *q14 = p14 + 2;
  *q14 = *p14;
  __CPROVER_assert(q14 - p14 == 2, "pointer difference");
  H<char, 15>::S *p15 = reinterpret_cast<P_S_char__15_>(buf);
  ++p15;
  p15 += 1;
  __CPROVER_assert((char *)p15 - buf == 30, "increment");
  H<char, 16>::S *p16 = reinterpret_cast<P_S_char__16_>(buf);
  __CPROVER_assert(bool(*p16), "conversion function");
  H<char, 17>::S &r17 = *reinterpret_cast<P_S_char__17_>(buf);
  __CPROVER_assert(r17.size() == 17, "reference");
  H<char, 18>::S *p18 = reinterpret_cast<P_S_char__18_>(buf);
  int caught = 0;
  try
  {
    throw *p18;
  }
  catch(const H<char, 18>::S &s)
  {
    caught = s.size();
  }
  __CPROVER_assert(caught == 18, "throw");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}

H<char, 7>::V *make_v()
{
  return new H<char, 7>::V;
}
