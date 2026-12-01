#include <initializer_list>

int which = 0;

struct jsont
{
  int v = 0;
  jsont() = default;
  explicit jsont(int x) : v(x)
  {
  }
};

struct json_numbert : jsont
{
  explicit json_numbert(int x) : jsont(x)
  {
  }
};

// as CBMC's json_arrayt
struct json_arrayt : jsont
{
  json_arrayt() = default;
  explicit json_arrayt(std::initializer_list<jsont> &&l)
  {
    which = static_cast<int>(l.size());
  }
  // its definition is ill-formed for two json_numbert, so it must not be
  // instantiated ([temp.inst]/11)
  template <typename B, typename E>
  json_arrayt(B &&b, E &&e) : jsont(b.no_such_member + e.no_such_member)
  {
  }
};

int main()
{
  auto a = json_arrayt{json_numbert{9}, json_numbert{6}};
  __CPROVER_assert(which == 2, "initializer-list constructor");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
