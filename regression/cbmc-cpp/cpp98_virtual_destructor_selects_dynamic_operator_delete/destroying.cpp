// N5008 [class.free]/4 Example 3, [expr.delete]/5, /8.1, /10: through a
// pointer to B, which has a virtual destructor, a D is deallocated by
// D::operator delete(void *), and an E by its destroying operator delete,
// which the delete-expression calls without running the destructor.  For
// an F deleted through a pointer to H, the search finds the destroying
// operator delete of F's second base W, which gets the address of the W
// subobject.
#include <cstddef>
#include <new>
int b_deletes = 0;
int d_deletes = 0;
int e_deletes = 0;
int e_destroyed = 0;
int f_destroyed = 0;
void *w_received = nullptr;
struct B
{
  virtual ~B()
  {
  }
  void operator delete(void *p, std::size_t)
  {
    ++b_deletes;
    ::operator delete(p);
  }
};
struct D : B
{
  void operator delete(void *p)
  {
    ++d_deletes;
    ::operator delete(p);
  }
};
struct E : B
{
  ~E()
  {
    ++e_destroyed;
  }
  void operator delete(E *p, std::destroying_delete_t)
  {
    ++e_deletes;
    p->~E();
    ::operator delete(p);
  }
};
struct H
{
  virtual ~H()
  {
  }
};
struct W
{
  int w;
  void operator delete(W *p, std::destroying_delete_t);
};
struct F : H, W
{
  ~F()
  {
    ++f_destroyed;
  }
};
void W::operator delete(W *p, std::destroying_delete_t)
{
  w_received = p;
  F *f = static_cast<F *>(p);
  f->~F();
  ::operator delete(f);
}
int main()
{
  B *bp = new D;
  delete bp;
  __CPROVER_assert(d_deletes == 1 && b_deletes == 0, "D::operator delete");
  bp = new E;
  delete bp;
  __CPROVER_assert(
    e_deletes == 1 && e_destroyed == 1 && b_deletes == 0,
    "E: destroying delete, one ~E");
  F *f = new F;
  W *w = f;
  H *hp = f;
  delete hp;
  __CPROVER_assert(
    w_received == w && f_destroyed == 1, "F: W's, with the W base");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
