// N5008 [expr.delete]/8: B declares no operator delete, so `delete b' for
// a B and for a D, which declares none either, calls the global one; for
// an E, which declares one, it calls E::operator delete ([expr.delete]/8.1).
int e_deletes = 0;
int destroyed = 0;
struct B
{
  virtual ~B()
  {
    ++destroyed;
  }
};
struct D : B
{
  int d;
};
struct E : B
{
  int e;
  void operator delete(void *p)
  {
    ++e_deletes;
    ::operator delete(p);
  }
};
int main()
{
  B *b = new D;
  delete b;
  __CPROVER_assert(destroyed == 1 && e_deletes == 0, "a D: the global one");
  b = new E;
  delete b;
  __CPROVER_assert(destroyed == 2 && e_deletes == 1, "an E: E's");
  b = new B;
  delete b;
  __CPROVER_assert(destroyed == 3 && e_deletes == 1, "a B: the global one");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
