// reinterpret_cast cannot select a function from an overload set.
typedef unsigned long size_type;
void *mc(void *p, int, size_type)
{
  return p;
}
const void *mc(const void *p, int, size_type)
{
  return p;
}
void *single(void *p, int, size_type)
{
  return p;
}
typedef void const *(*F)(void const *, int, size_type);
template <class...>
using void_t = void;
template <class G, class = void>
struct can_rc
{
  static const bool value = false;
};
template <class G>
struct can_rc<G, void_t<decltype(reinterpret_cast<G>(mc))>>
{
  static const bool value = true;
};
template <class G, class = void>
struct can_sc
{
  static const bool value = false;
};
template <class G>
struct can_sc<G, void_t<decltype(static_cast<G>(mc))>>
{
  static const bool value = true;
};
template <class G, class = void>
struct can_rc_single
{
  static const bool value = false;
};
template <class G>
struct can_rc_single<G, void_t<decltype(reinterpret_cast<G>(single))>>
{
  static const bool value = true;
};
int main()
{
  __CPROVER_assert(
    !can_rc<F>::value, "reinterpret_cast<F>(overload set) is ill-formed");
  __CPROVER_assert(can_sc<F>::value, "control: static_cast<F>(overload set)");
  __CPROVER_assert(
    can_rc_single<F>::value, "control: reinterpret_cast<F>(single)");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
