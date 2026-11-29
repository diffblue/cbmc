#include <cstdint>

static constexpr int width = 8;
static constexpr std::uint64_t shift = 4;

struct table
{
  std::uint64_t s[2];
};

template <typename F>
void for_each_index(F f)
{
  f(0);
  f(1);
}

int main()
{
  // a namespace-scope variable is never captured
  // ([expr.prim.lambda.capture]/7: only local entities are)
  __CPROVER_assert([&]() { return width; }() == 8, "namespace scope");

  // a local constexpr variable whose value is used is not odr-used, so the
  // capture-default does not capture it ([basic.def.odr]/5)
  constexpr int local = 3;
  __CPROVER_assert([&]() { return local + 1; }() == 4, "local");

  table t{{1, 2}};
  for_each_index([&](int i) { t.s[i] <<= shift; });
  __CPROVER_assert(t.s[0] == 16 && t.s[1] == 32, "compound shift");

  __CPROVER_assert(false, "WRONG (must FAIL)");
}
