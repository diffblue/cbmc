// as std::array<mp_integer, 7> in CBMC's own shadow_memory_util unit test
#include <array>
class big
{
  unsigned size;
  unsigned length;
  unsigned *digit;

public:
  long v;
  big() : v(-1)
  {
  }
  big(int x) : v(x)
  {
  }
  big(const big &o) : v(o.v)
  {
  }
  ~big()
  {
  }
};
int main()
{
  auto values = std::array<big, 3>{{1, 2, 3}};
  auto partial = std::array<big, 3>{{4}};
  __CPROVER_assert(values[0].v == 1 && values[2].v == 3, "elements");
  __CPROVER_assert(
    partial[0].v == 4 && partial[1].v == -1, "value-initialized rest");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
