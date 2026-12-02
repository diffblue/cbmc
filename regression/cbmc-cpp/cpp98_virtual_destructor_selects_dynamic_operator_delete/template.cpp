// N5008 [expr.delete]/8.1, [class.dtor]/15, [temp.inst]/4: the
// deallocation function of a class template specialization, the dynamic
// type, is odr-used by the delete-expression through the base pointer and
// is instantiated, also when only a placement form of it is used by the
// new-expression (P<int>).
#include <cstddef>
int d_deletes = 0;
int p_deletes = 0;
struct B
{
  virtual ~B()
  {
  }
};
template <class T>
struct D : B
{
  T v;
  void operator delete(void *p)
  {
    ++d_deletes;
    ::operator delete(p);
  }
};
template <class T>
struct P : B
{
  T v;
  void *operator new(std::size_t n, int)
  {
    return ::operator new(n);
  }
  void operator delete(void *p, int)
  {
    ::operator delete(p);
  }
  void operator delete(void *p)
  {
    ++p_deletes;
    ::operator delete(p);
  }
};
int main()
{
  B *b = new D<int>;
  delete b;
  __CPROVER_assert(d_deletes == 1, "D<int>::operator delete");
  b = new(1) P<int>;
  delete b;
  __CPROVER_assert(p_deletes == 1, "P<int>::operator delete(void *)");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
