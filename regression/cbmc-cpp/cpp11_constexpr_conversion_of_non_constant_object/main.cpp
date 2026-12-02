// A constexpr conversion function called on a function parameter yields a
// constant expression when it does not read the object.
struct index
{
  constexpr operator unsigned long() const
  {
    return 2;
  }
};
template <unsigned long I>
struct box
{
  static const int value = I;
};
int h(index idx)
{
  static_assert(static_cast<unsigned long>(idx) == 2, "a constant");
  constexpr unsigned long j = idx;
  return box<j>::value;
}
int main()
{
  __CPROVER_assert(h(index{}) == 2, "constant from a parameter's conversion");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
