// Rejects-invalid: N5008 [temp.deduct.type]/20 -- if P contains <i> and the
// type of i differs from the type of the corresponding template parameter of
// the template named by the simple-template-id, deduction fails.  Deducing
// `long... _Uf` from `indices<0ul, 1ul>` (parameters of type unsigned
// long) is therefore a deduction failure, so no constructor matches and the
// program is ill-formed.  g++ and clang++ both reject ("deduced
// non-type template argument does not have the same type as the
// corresponding template parameter").
extern "C" void __CPROVER_assert(bool, const char *);
template <unsigned long...>
struct indices
{
};
struct impl
{
  int n;
  // deducing long... _Uf from indices<unsigned long...> arguments:
  // [temp.deduct.type]/20 -- the type of _Uf (long) is not the type of
  // indices' template parameter (unsigned long), so this candidate never
  // matches.
  template <long... _Uf>
  impl(indices<_Uf...>) : n(sizeof...(_Uf))
  {
  }
};
int main()
{
  indices<0ul, 1ul> idx;
  impl i(idx);
  __CPROVER_assert(i.n == 2, "should not typecheck");
  return 0;
}
