// Conversions between pointers to member classes of class template
// specializations that are only named by typedefs of pointer types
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
alignas(8) char buf[64];

template <class T>
struct C
{
  typedef typename G<T>::D *PD;
  typedef typename G<T>::B *PB;
};

int take_base(C<char>::PB pb)
{
  return int((char *)pb - buf);
}
C<short>::PB returned(C<short>::PD pd)
{
  return pd;
}
int overload(void *)
{
  return 1;
}
int overload(C<int>::PB)
{
  return 2;
}

int main()
{
  C<long>::PD pd1 = reinterpret_cast<C<long>::PD>(buf);
  C<long>::PB pb1 = reinterpret_cast<C<long>::PB>(buf + 8);
  __CPROVER_assert(pd1 == pb1, "equality");
  C<char>::PD pd2 = reinterpret_cast<C<char>::PD>(buf);
  __CPROVER_assert(take_base(pd2) == 1, "argument");
  C<short>::PD pd3 = reinterpret_cast<C<short>::PD>(buf);
  __CPROVER_assert((char *)returned(pd3) - buf == 2, "return");
  C<int>::PD pd4 = reinterpret_cast<C<int>::PD>(buf);
  __CPROVER_assert(overload(pd4) == 2, "overload resolution");
  C<unsigned>::PD pd5 = reinterpret_cast<C<unsigned>::PD>(buf);
  C<unsigned>::PB pb5 = reinterpret_cast<C<unsigned>::PB>(buf + 4);
  bool b = pd5 != 0;
  __CPROVER_assert((b ? pb5 : pd5) == pb5, "conditional");
  C<unsigned long>::PD pd6 = reinterpret_cast<C<unsigned long>::PD>(buf);
  __CPROVER_assert(
    (char *)(G<unsigned long>::B *)pd6 - buf == 8, "C-style cast to the base");
  C<unsigned short>::PD pd7 = reinterpret_cast<C<unsigned short>::PD>(buf);
  G<unsigned short>::B &rb7 = *pd7;
  __CPROVER_assert((char *)&rb7 - buf == 2, "reference to the base");
  C<unsigned char>::PD pd8 = reinterpret_cast<C<unsigned char>::PD>(buf);
  __CPROVER_assert(
    (char *)static_cast<G<unsigned char>::B *>(pd8) - buf == 1, "static_cast");
  C<signed char>::PB pb9 = reinterpret_cast<C<signed char>::PB>(buf + 1);
  __CPROVER_assert(
    (char *)(G<signed char>::D *)pb9 == buf, "C-style cast to the derived");
  __CPROVER_assert(pd1 < pb1 + 1, "relational");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
