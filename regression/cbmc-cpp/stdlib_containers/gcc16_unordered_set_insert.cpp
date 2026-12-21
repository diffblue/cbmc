// std::unordered_set<int> with libstdc++ 16's headers: after insert(42),
// size() == 1 and count(42) == 1.
#include <unordered_set>
extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  std::unordered_set<int> s;
  s.insert(42);
  __CPROVER_assert(s.size() == 1 && s.count(42) == 1, "unordered_set insert");
  return 0;
}
