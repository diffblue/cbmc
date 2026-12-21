// N5008 [temp.inst]/2: constructing a temporary of a class template
// specialization is a context that requires a completely-defined type and thus
// implicitly instantiates the specialization.  Here std::pair<DS, DS> is
// constructed explicitly.  g++/clang++ compile this and p.first/p.second hold
// the constructor arguments, so p.first.no == 5.
//
// When a class (R) has a member std::unordered_map<DS, DS>, the libstdc++
// hashtable machinery names std::pair<DS, DS> (distinct from the map's
// value_type std::pair<const DS, DS>) within a typedef, which does not
// require a complete type.  The later construction of a std::pair<DS, DS>
// temporary does, and needs the class's constructors, not only implicit
// members.  The converting constructor DS(const std::string &) makes the
// trait evaluation name the non-const std::pair<DS, DS>, and the order of
// the includes matters.
//
// Reduced from goto-cc on CBMC's src/util/rename_symbol.cpp and
// replace_symbol.cpp (std::unordered_map<irep_idt, irep_idt> members).
// assertion.2 must FAIL, proving assertion.1 is non-vacuous.

#include <string>
#include <unordered_map>

struct DS
{
  unsigned no;
  DS() : no(0)
  {
  }
  DS(const std::string &) : no(2)
  {
  }
  bool operator==(const DS &o) const
  {
    return no == o.no;
  }
};

namespace std
{
template <>
struct hash<DS>
{
  std::size_t operator()(const DS &d) const
  {
    return d.no;
  }
};
} // namespace std

extern "C" void __CPROVER_assert(int, const char *);

// The member unordered_map<DS, DS> names std::pair<DS, DS> in a typedef.
struct R
{
  std::unordered_map<DS, DS> m;
};

int main()
{
  R r;
  (void)r;
  DS a, b;
  a.no = 5;
  b.no = 9;
  // The construction std::pair<DS,DS>(a,b) appears as a sub-expression (not a
  // variable declaration), so resolving its constructor call is the first
  // place that needs the complete std::pair<DS,DS>.
  __CPROVER_assert(
    std::pair<DS, DS>(a, b).first.no == 5,
    "pair<DS,DS> constructed with a member unordered_map present");
  __CPROVER_assert(std::pair<DS, DS>(a, b).first.no == 9, "WRONG must FAIL");
  return 0;
}
