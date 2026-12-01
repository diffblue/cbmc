// as libstdc++'s _Enable_copy_move<false, false, true, true>, a base of
// std::optional<std::ifstream>
struct move_only_base
{
  move_only_base() = default;
  move_only_base(const move_only_base &) = delete;
  move_only_base(move_only_base &&) = default;
  move_only_base &operator=(const move_only_base &) = delete;
  move_only_base &operator=(move_only_base &&) = default;
};

struct derived : private move_only_base
{
  int v = 0;
};

int main()
{
  derived d;
  derived e;
  e.v = 2;
  d = static_cast<derived &&>(e);
  __CPROVER_assert(d.v == 2, "move assignment");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
