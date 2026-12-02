// Inserting into a std::unordered_set in C++20.
#include <unordered_set>

int main()
{
  std::unordered_set<int> set;
  set.insert(1);
  __CPROVER_assert(set.size() == 1, "one element after insert");
  __CPROVER_assert(set.count(1) == 1, "the element is found");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
