// E::C with E bound to an enumeration that has no enumerator C.
enum class CC
{
  A,
  B
};
template <class E>
E second()
{
  return E::C;
}
int main()
{
  CC c = second<CC>();
  __CPROVER_assert(c == CC::B, "no enumerator C");
  return 0;
}
