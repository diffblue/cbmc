// N5008 [temp.inst]/11, [temp.explicit]: an explicit instantiation
// declaration (extern template) must not force the instantiation of an
// unused non-virtual member, here one whose body is ill-formed for T = int.
// S<int>::good() is used, so [temp.explicit] requires an explicit
// instantiation definition of it somewhere in the program; the one after
// main names only good() and does not instantiate bad() either.

template <class T>
struct S
{
  T value;
  void good()
  {
    value = value;
  }
  void bad()
  {
    T t;
    t.no_such_method();
  } // ill-formed for T=int; never called
};

extern template struct S<int>;

int main()
{
  S<int> s;
  s.value = 3;
  s.good();
  __CPROVER_assert(s.value == 3, "value preserved");
  return 0;
}

template void S<int>::good();
