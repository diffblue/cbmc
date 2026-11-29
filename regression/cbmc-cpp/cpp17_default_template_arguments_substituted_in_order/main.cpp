// N5008 [temp.deduct.general]/5: the default template arguments are
// substituted in order, and when one fails, deduction fails: the following
// ones are not substituted.
template <class T>
struct value_of
{
  static_assert(sizeof(T) == 0, "value_of instantiated");
  using type = typename T::value_type;
};

template <
  class T,
  class R = typename T::checked,
  class V = typename value_of<T>::type>
int f(const T &)
{
  return 1;
}

int f(...)
{
  return 2;
}

struct A
{
};

int main()
{
  __CPROVER_assert(f(A{}) == 2, "the fallback");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
