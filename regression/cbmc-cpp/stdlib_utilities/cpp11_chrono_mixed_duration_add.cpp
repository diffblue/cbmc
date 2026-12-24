// N5008 [time.duration.nonmember]: operator+ on durations of different
// periods converts both operands to their common_type
// (`__cd(__lhs).count() + __cd(__rhs).count()`) -- minutes(1) + seconds(30)
// is seconds(90).
//
// The instantiated
// std::chrono::operator+(duration<long, ratio<1,1>>, duration<long, ratio<60,1>>)
// must convert: its body resolves the local alias `__cd` and calls the
// `duration` converting constructor.  If that body is dropped, the call
// returns NONDET and the sum is garbage.  The pieces are simpler on their
// own: same-type operator+, duration_cast<seconds>(minutes(1)), the
// converting constructor `seconds s = m;`, and common_type<minutes,
// seconds> deducing seconds.  Only the mixed-period operator+ body combines
// them.
//
// g++/clang++ verify at runtime.
extern "C" void __CPROVER_assert(bool, const char *);
#include <chrono>

int main()
{
  using namespace std::chrono;
  auto d = minutes(1) + seconds(30);
  __CPROVER_assert(duration_cast<seconds>(d).count() == 90, "90 seconds");
  auto e = seconds(30) + minutes(1);
  __CPROVER_assert(e.count() == 90, "commuted");
  return 0;
}
