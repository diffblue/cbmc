// N5008 [stmt.return]/2: `return { a, b };` in a function whose return type
// is a class type list-initializes a temporary of the return type from the
// braced-init-list, with [over.match.list] overload resolution among the
// class's constructors.  The non-POD return class type here has MULTIPLE
// overloaded constructors (including a SFINAE-guarded template one), as in
// the multi-element braced return of _Try_emplace in MSVC's `<map>`.

// Helpers for the SFINAE-guarded constructor below.
template <class...>
using void_t = void;

template <bool, class T = void>
struct enable_if
{
};
template <class T>
struct enable_if<true, T>
{
  using type = T;
};

template <bool B, class T = void>
using enable_if_t = typename enable_if<B, T>::type;

template <class T, class U>
struct is_constructible
{
  static constexpr bool value = true;
};

struct my_pair
{
  int *first;
  bool second;

  // Regular two-argument constructor (the one that should be picked).
  my_pair(int *a, bool b) : first(a), second(b)
  {
  }

  // Templated SFINAE-guarded constructor to mimic MSVC's
  //   template <class U1, class U2, enable_if_t<...>> pair(U1&&, U2&&);
  // For lvalue arguments both constructors are exact matches, and the
  // non-template one wins ([over.match.best]).
  template <
    class U1,
    class U2,
    enable_if_t<
      is_constructible<int *, U1>::value && is_constructible<bool, U2>::value,
      int> = 0>
  my_pair(U1 &&a, U2 &&b) : first(static_cast<int *>(a)), second(bool(b))
  {
  }
};

my_pair make_via_brace_return(int *p, bool b)
{
  return {p, b};
}

int main()
{
  int x = 17;
  my_pair r = make_via_brace_return(&x, true);
  __CPROVER_assert(
    *r.first == 17 && r.second == true,
    "multi-element braced return picks correct ctor");
  return 0;
}
