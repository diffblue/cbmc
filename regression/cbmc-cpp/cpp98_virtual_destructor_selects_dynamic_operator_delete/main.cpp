// Deleting through a base pointer with a virtual destructor uses the dynamic
// type's operator delete.
int base_deletes = 0;
int derived_deletes = 0;
struct B
{
  virtual ~B()
  {
  }
  void operator delete(void *p)
  {
    ++base_deletes;
    ::operator delete(p);
  }
};
struct D : B
{
  void operator delete(void *p)
  {
    ++derived_deletes;
    ::operator delete(p);
  }
};
int main()
{
  B *b = new D;
  delete b;
  __CPROVER_assert(derived_deletes == 1, "D::operator delete is called");
  __CPROVER_assert(base_deletes == 0, "B::operator delete is not called");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
