// Regression for [over.match.copy]/1 + [over.ics.user] + [temp.deduct]:
// a user-defined conversion sequence may select a *function-template*
// converting constructor.  Once its template arguments are deduced, such
// a constructor's specialization is a candidate in copy-initialization
// like any non-explicit converting constructor ([over.match.copy]/1),
// notably for `return v;' where the return type is a class whose viable
// converting constructor is a template.
//
// This pattern is the shape of `std::optional<T>`'s converting
// constructor `optional(_Up&&)`; CBMC's own source returns `T` into
// `std::optional<T>` in several places.  The synthetic container here
// has the same ingredients (member function-template converting
// constructor + forwarding reference + SFINAE guard) without the deeper
// libstdc++ `_Optional_base` payload machinery.

#include <type_traits>

template <typename T>
struct myopt
{
  bool engaged;
  T value;

  myopt() : engaged(false), value()
  {
  }

  // Function-template converting constructor with a forwarding
  // reference and a SFINAE guard, mirroring libstdc++
  // `optional(_Up&&)`.
  template <
    typename U = T,
    std::enable_if_t<
      std::is_constructible_v<T, U> && std::is_convertible_v<U, T>,
      bool> = true>
  myopt(U &&v) : engaged(true), value(static_cast<T>(v))
  {
  }
};

// `return x;` copy-initializes the `myopt<int>` return value from
// `int` via the converting constructor template.
myopt<int> get(int x)
{
  return x;
}

int main()
{
  auto r = get(5);
  return r.engaged ? 0 : 1;
}
