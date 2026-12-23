// N5008 [temp.inst]/11: an unused non-virtual member function must NOT be
// instantiated.  unused() is never called, so its body -- including its
// assertion -- must not enter the goto program, and the "must never appear"
// assertion must not show up in the output at all.
//
// This makes instantiation observable in the output: in the other
// lazy-instantiation tests of this directory the unused bodies are
// ill-formed, so instantiating them would only produce a conversion error.

template <class T>
struct S
{
  T v;
  void use()
  {
    v = v;
  }
  void unused()
  {
    __CPROVER_assert(0, "must never appear");
  }
};

int main()
{
  S<int> s;
  s.v = 1;
  s.use();
  __CPROVER_assert(s.v == 1, "v preserved");
  return 0;
}
