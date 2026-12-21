extern "C" void __CPROVER_assert(bool, const char *);

// Reduced from CBMC's src/goto-programs/remove_const_function_pointers.cpp
// -- the shape of libstdc++'s unordered_set: the member insert's return
// type names an alias template (__uset_hashtable) whose DEFAULT argument
// evaluates __cache_default<...>::value, a static inherited through a
// decltype base chain (__not_ : __bool_constant<__and_<>::value>, __and_ :
// decltype(integral_constant<false> object)).  The default must be
// evaluated for the member's type to form, and the member call names the
// member insert, not the free std::insert template.  The std namespace and
// the free insert are both needed: this file's definition of std::__and_
// has the same name as the one in the real <type_traits>.
// g++/clang++ accept (-std=c++17, no warnings) and verify at runtime.

namespace std
{
template <int __v>
struct integral_constant
{
  static constexpr int value = __v;
};
template <bool __v>
using __bool_constant = integral_constant<__v>;
integral_constant<false> __trans_tmp_1;
template <typename...>
struct __and_ : decltype(__trans_tmp_1)
{
};
template <typename>
struct __not_ : __bool_constant<__and_<>::value>
{
};
template <typename T1>
struct pair
{
  T1 first;
};
template <typename, typename>
using __cache_default = __not_<int>;
template <bool>
using __uset_traits = int;
template <
  typename _Value,
  typename _Hash,
  typename = __uset_traits<__cache_default<_Value, _Hash>::value>>
using __uset_hashtable = int;
template <typename>
void insert();
struct unordered_set
{
  pair<__uset_hashtable<int, int>> insert()
  {
    return {42};
  }
};
} // namespace std

int main()
{
  std::unordered_set resolved_functions;
  std::pair<int> r = resolved_functions.insert();
  __CPROVER_assert(r.first == 42, "member insert resolved");
  return 0;
}
