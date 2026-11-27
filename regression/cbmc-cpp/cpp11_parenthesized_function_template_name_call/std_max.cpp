#include <algorithm>
#include <vector>
extern "C" void __CPROVER_assert(bool, const char *);

struct S
{
  int x;
};

int main()
{
  // instantiates std::initializer_list<S>; S has no operator<
  std::vector<S> v{S{1}, S{2}};
  std::size_t a = 3, b = 4;
  // as in libstdc++'s vector::_M_check_len
  std::size_t m = (std::max)(a, b);
  __CPROVER_assert(m == 4 && v.size() == 2, "max");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
