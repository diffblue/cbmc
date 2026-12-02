// N5008 [expr.delete]/8.1, /10: deleting a Z through a pointer to its
// second base Y, which has a virtual destructor, calls Z's deallocation
// function with the address and the size of the Z object.
#include <cstddef>
void *freed = 0;
std::size_t freed_size = 0;
int y_deletes = 0;
int z_deletes = 0;
int destroyed = 0;
struct X
{
  int x;
  virtual ~X()
  {
  }
};
struct Y
{
  int y;
  virtual ~Y()
  {
  }
  void operator delete(void *p)
  {
    ++y_deletes;
    ::operator delete(p);
  }
};
struct Z : X, Y
{
  int z;
  ~Z()
  {
    ++destroyed;
  }
  void operator delete(void *p, std::size_t n)
  {
    ++z_deletes;
    freed = p;
    freed_size = n;
    ::operator delete(p);
  }
};
int main()
{
  Z *z = new Z;
  Y *p = z;
  __CPROVER_assert((void *)p != (void *)z, "Y is not at offset 0");
  delete p;
  __CPROVER_assert(destroyed == 1, "Z is destroyed");
  __CPROVER_assert(z_deletes == 1 && y_deletes == 0, "Z::operator delete");
  __CPROVER_assert(freed == z, "with the address of the Z object");
  __CPROVER_assert(freed_size == sizeof(Z), "with the size of Z");
  Y *y = new Y;
  delete y;
  __CPROVER_assert(z_deletes == 1 && y_deletes == 1, "Y::operator delete");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
