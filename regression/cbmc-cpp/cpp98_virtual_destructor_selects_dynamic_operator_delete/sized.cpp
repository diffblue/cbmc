// N5008 [expr.delete]/10: a sized deallocation function selected for the
// dynamic type receives the size of the most derived object, here the
// inherited B::operator delete called for a D deleted through a B *.
#include <cstddef>
void *freed = 0;
std::size_t freed_size = 0;
int b_deletes = 0;
struct B
{
  int b;
  virtual ~B()
  {
  }
  void operator delete(void *p, std::size_t n)
  {
    ++b_deletes;
    freed = p;
    freed_size = n;
    ::operator delete(p);
  }
};
struct D : B
{
  int d[4];
};
int main()
{
  D *d = new D;
  B *b = d;
  delete b;
  __CPROVER_assert(b_deletes == 1, "B::operator delete is called");
  __CPROVER_assert(freed == d, "with the address of the D object");
  __CPROVER_assert(freed_size == sizeof(D), "with the size of D");
  B *b2 = new B;
  delete b2;
  __CPROVER_assert(
    b_deletes == 2 && freed == b2 && freed_size == sizeof(B),
    "a B object with the size of B");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
