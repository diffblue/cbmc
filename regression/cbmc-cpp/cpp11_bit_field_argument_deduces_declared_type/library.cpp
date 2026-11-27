#include <optional>
#include <tuple>
extern "C" void __CPROVER_assert(bool, const char *);
// the shape of a version tuple whose components are bit-fields
struct version
{
  unsigned major : 16;
  unsigned minor : 15;
  unsigned has_minor : 1;
  std::optional<unsigned> get_minor() const
  {
    if(!has_minor)
      return std::nullopt;
    return minor;
  }
  friend bool operator<(const version &x, const version &y)
  {
    return std::tie(x.major, x.minor) < std::tie(y.major, y.minor);
  }
};
int main()
{
  version v{1, 2, 1};
  version w{1, 3, 1};
  __CPROVER_assert(v.get_minor() == 2u, "optional from a bit-field");
  __CPROVER_assert(v < w && !(w < v), "std::tie of bit-fields");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
