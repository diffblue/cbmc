// N5008 [expr.delete]/5-6: deleting a null pointer value invokes no
// destructor; whether a deallocation function is called is unspecified,
// and CBMC, as GCC and Clang do, calls none, also when a derived class
// declares its own.
int b_deletes = 0;
int d_deletes = 0;
int destroyed = 0;
struct B
{
  virtual ~B()
  {
    ++destroyed;
  }
  void operator delete(void *p)
  {
    ++b_deletes;
    ::operator delete(p);
  }
};
struct D : B
{
  int d;
  void operator delete(void *p)
  {
    ++d_deletes;
    ::operator delete(p);
  }
};
B *make(bool b)
{
  return b ? new D : 0;
}
int main()
{
  B *b = make(false);
  delete b;
  __CPROVER_assert(
    destroyed == 0 && b_deletes == 0 && d_deletes == 0, "nothing is called");
  b = make(true);
  delete b;
  __CPROVER_assert(
    destroyed == 1 && b_deletes == 0 && d_deletes == 1,
    "D::operator delete for a D");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
