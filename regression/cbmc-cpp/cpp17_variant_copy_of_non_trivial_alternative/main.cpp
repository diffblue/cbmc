// Copying and moving a std::variant whose alternatives are not trivially
// copyable (CBMC's response_or_errort, a std::variant of a class and a
// std::vector<std::string>).
#include <string>
#include <variant>
#include <vector>
struct S
{
  int x;
  S(int v) : x(v)
  {
  }
  S(const S &o) : x(o.x)
  {
  }
  S(S &&o) : x(o.x)
  {
  }
  ~S()
  {
  }
};
int main()
{
  std::variant<S, std::vector<std::string>> v{S{1}};
  auto w = v;
  auto m = std::move(w);
  __CPROVER_assert(std::get<0>(m).x == 1, "copied and moved");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
