// begin and end of a range-based for are found by argument-dependent lookup
// only: also inside a class with members of these names, and as hidden
// friends.
namespace n
{
struct R
{
  int data[3] = {1, 2, 3};
};
const int *begin(const R &r)
{
  return r.data;
}
const int *end(const R &r)
{
  return r.data + 3;
}
struct H
{
  int data[2] = {4, 5};
  friend const int *begin(const H &h)
  {
    return h.data;
  }
  friend const int *end(const H &h)
  {
    return h.data + 2;
  }
};
// only a member begin: the member form needs both
struct B
{
  int data[2] = {7, 8};
  int begin;
};
const int *begin(const B &b)
{
  return b.data;
}
const int *end(const B &b)
{
  return b.data + 2;
}
} // namespace n
struct C
{
  int *begin();
  int *end();
  int sum(const n::R &r)
  {
    int s = 0;
    for(int x : r)
      s += x;
    return s;
  }
};
int main()
{
  C c;
  n::R r;
  __CPROVER_assert(c.sum(r) == 6, "inside a class with begin and end");
  n::H h;
  int s = 0;
  for(int x : h)
    s += x;
  __CPROVER_assert(s == 9, "hidden friends");
  n::B b;
  s = 0;
  for(int x : b)
    s += x;
  __CPROVER_assert(s == 15, "member begin only");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
