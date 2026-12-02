// begin and end of a range-based for are not found by ordinary unqualified
// lookup: m is not associated with n::R.
namespace n
{
struct R
{
  int data[3] = {1, 2, 3};
};
} // namespace n
namespace m
{
const int *begin(const n::R &r)
{
  return r.data;
}
const int *end(const n::R &r)
{
  return r.data + 3;
}
} // namespace m
int main()
{
  using m::begin;
  using m::end;
  n::R r;
  int sum = 0;
  for(int x : r)
    sum += x;
  return sum;
}
