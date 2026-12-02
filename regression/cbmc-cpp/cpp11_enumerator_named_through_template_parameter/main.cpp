// E::X with a template parameter E bound to an enumeration names an
// enumerator.
template <bool, class T = void>
struct enable_if
{
};
template <class T>
struct enable_if<true, T>
{
  typedef T type;
};
template <class E, class = void>
struct is_bm
{
  static const bool value = false;
};
template <class E>
struct is_bm<E, typename enable_if<sizeof(E::LARGEST) >= 0>::type>
{
  static const bool value = true;
};
enum class CC : unsigned char
{
  A,
  B,
  LARGEST = B
};
enum UE
{
  UA,
  UB
};
template <class E>
E second()
{
  return E::B;
}
template <class E>
int ue_second()
{
  return (int)E::UB;
}
int main()
{
  __CPROVER_assert(second<CC>() == CC::B, "E::B for a scoped enumeration");
  __CPROVER_assert(ue_second<UE>() == 1, "E::UB for an unscoped enumeration");
  __CPROVER_assert(
    is_bm<CC>::value, "sizeof(E::LARGEST) in a partial specialization");
  __CPROVER_assert(!is_bm<UE>::value, "control: no LARGEST");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
