#include <type_traits>
#include <vector>

// a class template whose copy assignment is ill-formed for a T without one
template <typename T>
struct holder
{
  T *p = nullptr;
  holder &operator=(const holder &other)
  {
    *p = *other.p;
    return *this;
  }
};

struct loopt
{
};

struct framet
{
  struct active_loopt
  {
    explicit active_loopt(loopt &_loop) : loop(_loop)
    {
    }
    // a reference member: the copy assignment is deleted
    loopt &loop;
  };
  std::vector<active_loopt> active_loops;
  holder<active_loopt> h;
};

int main()
{
  // the implicit framet::operator= is not deleted, but defining it would
  // instantiate the ill-formed assignments of its members
  __CPROVER_assert(
    std::is_copy_assignable<framet>::value, "is_copy_assignable");
  __CPROVER_assert(
    __is_assignable(framet &, const framet &), "__is_assignable");
  // copying a vector<framet> asks for is_assignable<framet &, const framet &>
  std::vector<framet> stack(1);
  std::vector<framet> copy = stack;
  __CPROVER_assert(copy.size() == 1, "copied");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
