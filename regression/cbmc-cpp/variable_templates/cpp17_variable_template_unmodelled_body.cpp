// [temp.pre]/3 variable templates whose initializer depends on a library
// helper that is hard to evaluate for some argument types.
//
// Mirrors the libstdc++ pattern found while dog-fooding:
//
//   namespace std {
//     // class template with chained __and_ / __is_destructible_safe
//     // bases.
//     template<typename T>
//       struct is_trivially_destructible : ... { };
//
//     // variable template body uses ::value of the class template.
//     template<typename T>
//       inline constexpr bool is_trivially_destructible_v =
//         is_trivially_destructible<T>::value;
//   }
//
// The inline constexpr variable template is used as the default argument
// of a non-type bool template parameter, for a trivial class and for a
// class with a user-provided destructor; each use must be a bool value.
//
// `__is_trivially_destructible' is a Clang builtin: clang++ 18 accepts this
// program, g++ 13 and 14 reject it ("was not declared in this scope").

template <typename T>
struct unmodelled_helper
{
  // A builtin type trait, evaluated for both a trivial and a non-trivial
  // class type.
  static constexpr bool value = __is_trivially_destructible(T);
};

template <typename T>
inline constexpr bool helper_v = unmodelled_helper<T>::value;

// Use the variable template as a default arg of a non-type bool
// template parameter.
template <typename T, bool /*Has*/ = helper_v<T>>
struct payload
{
  T x;
};

struct trivial
{
  int x;
};
struct nontrivial
{
  int *p;
  ~nontrivial()
  {
    delete p;
  }
  nontrivial() : p(nullptr)
  {
  }
};

int main()
{
  payload<trivial> p1;
  payload<nontrivial> p2;
  (void)p1;
  (void)p2;
  return 0;
}
