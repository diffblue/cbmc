// The shape of gap 29: a constructor template constrained by
// std::forward_iterator and an operator== taking that class made
// std::bidirectional_iterator<It> false after std::sentinel_for<It, It> had
// been checked, and std::ranges::sort of a vector had no operator().
#include <iterator>
#include <vector>

struct S
{
  template <std::forward_iterator I>
  S(I first, I last)
  {
  }
};

bool operator==(const S &, int);

struct R
{
  int t;
};

using It = std::vector<R *>::iterator;
static_assert(std::sentinel_for<It, It>, "sentinel");
static_assert(std::bidirectional_iterator<It>, "bidirectional");

int main()
{
  R r{1};
  std::vector<R *> v{&r};
  __CPROVER_assert(v.front()->t == 1, "the vector");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
