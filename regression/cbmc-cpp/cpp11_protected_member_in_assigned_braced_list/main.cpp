// N5008 [class.access.general]/6, [expr.assign]/9: in `v = {bias, 3}', inside
// a member function of dec, the element `bias' names dec's protected member
// where it appears, which is accessible.  (CBMC's own smt2_dec.cpp,
// `argv = {solver_binary_or_empty, temp_file_problem()}' with a
// std::vector<std::string>, dog-fooding.)
#include <initializer_list>
struct S
{
  int v;
  S(int x) : v(x)
  {
  }
};
struct V
{
  int f = 0;
  V() = default;
  V(std::initializer_list<S> l) : f(l.begin()->v)
  {
  }
  V &operator=(const V &o)
  {
    f = o.f;
    return *this;
  }
  V &operator=(std::initializer_list<S> l)
  {
    f = l.begin()->v + 1;
    return *this;
  }
};
struct dec
{
  int run()
  {
    V v;
    v = {bias, 3};
    return v.f;
  }

protected:
  int bias = 10;
};
int main()
{
  dec d;
  __CPROVER_assert(d.run() == 11, "protected member in an assigned list");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
