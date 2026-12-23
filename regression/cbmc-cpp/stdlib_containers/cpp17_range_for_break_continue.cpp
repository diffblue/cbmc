// [stmt.ranged], [stmt.break], [stmt.cont]: `break` and `continue` are
// permitted inside the body of a range-based `for` loop, which is
// equivalent to a `for` statement ([stmt.ranged]/1).  The loop here
// iterates over a std::vector<int>, so it uses the class-typed range
// form (begin/end iterators with `!=`/`++`/`*`).

#include <vector>

int sum_skipping(const std::vector<int> &v, int skip)
{
  int sum = 0;
  for(const auto &x : v)
  {
    if(x == skip)
      continue;
    if(x < 0)
      break;
    sum += x;
  }
  return sum;
}

int main()
{
  std::vector<int> v{1, 2, 3, 4, 5};
  int s = sum_skipping(v, 3);
  (void)s;
  return 0;
}
