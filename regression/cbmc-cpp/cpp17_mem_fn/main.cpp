// N5008 [func.memfn]: std::mem_fn of a member function and of a data
// member
#include <functional>
struct B
{
  int b = 2;
  int g(int x)
  {
    return b + x;
  }
  int h() const
  {
    return b * 10;
  }
};
int main()
{
  B obj;
  auto mg = std::mem_fn(&B::g);
  auto mh = std::mem_fn(&B::h);
  auto mb = std::mem_fn(&B::b);
  __CPROVER_assert(mg(obj, 3) == 5, "member function");
  __CPROVER_assert(mg(&obj, 4) == 6, "through a pointer");
  __CPROVER_assert(mh(obj) == 20, "const member function");
  __CPROVER_assert(mb(obj) == 2, "data member");
  __CPROVER_assert(std::invoke(&B::g, obj, 1) == 3, "invoke");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
