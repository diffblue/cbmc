// as Catch2's Generators<T>::populate in CBMC's own c_typecheck_base test
template <typename T, typename U>
const char *convert(U &&val)
{
  // N5008 [expr.type.conv]/2: as the cast expression (T)val
  return T(static_cast<U &&>(val));
}
int main()
{
  const char *p = convert<const char(&)[3]>("abcd");
  __CPROVER_assert(p[0] == 'a', "reinterpreted");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
