// A range-based for over a class whose begin and end are found by
// argument-dependent lookup.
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
} // namespace n
int main()
{
  n::R r;
  int sum = 0;
  for(int x : r)
    sum += x;
  __CPROVER_assert(sum == 6, "range-for over ADL begin/end");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
