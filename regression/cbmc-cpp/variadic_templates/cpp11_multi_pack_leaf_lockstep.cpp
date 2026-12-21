// N5008 [temp.variadic]/8,9: __tuple_impl's leaf-construction shape --
// a base-specifier pack expansion over TWO parallel packs
// (`leaf<Ix, Tp>...`) plus a constructor whose mem-initializer pack
// expansions cover a three-pack lockstep
// (`leaf<Uf, Tf>(static_cast<Up&&>(u))...`) and a template-pack-only
// EMPTY expansion (`leaf<Ul, Tl>()...`).  The base-specifier expansion must
// substitute every referenced pack, not only the first (otherwise the
// parallel packs collapse to the scalar element: leaf<k,int> for every k of
// tuple<int,double,char>).  A mem-initializer expansion that mentions NO
// function parameter pack expands by the template packs' common arity (zero
// here, so it is dropped).
extern "C" void __CPROVER_assert(bool, const char *);
typedef unsigned long size_t;
template <size_t...>
struct idx
{
};
template <class...>
struct types
{
};
template <size_t I, class T>
struct leaf
{
  T val;
  leaf() : val()
  {
  }
  explicit leaf(T &&t) : val(t)
  {
  }
};
template <class Idx, class... Tp>
struct impl;
template <size_t... Ix, class... Tp>
struct impl<idx<Ix...>, Tp...> : leaf<Ix, Tp>...
{
  template <size_t... Uf, class... Tf, size_t... Ul, class... Tl, class... Up>
  explicit impl(idx<Uf...>, types<Tf...>, idx<Ul...>, types<Tl...>, Up &&...u)
    : leaf<Uf, Tf>(static_cast<Up &&>(u))..., leaf<Ul, Tl>()...
  {
  }
};
int main()
{
  impl<idx<0, 1, 2>, int, double, char> t(
    idx<0, 1, 2>(),
    types<int, double, char>(),
    idx<>(),
    types<>(),
    1,
    2.0,
    'a');
  __CPROVER_assert(static_cast<leaf<0, int> &>(t).val == 1, "leaf0");
  __CPROVER_assert(static_cast<leaf<1, double> &>(t).val == 2.0, "leaf1");
  __CPROVER_assert(static_cast<leaf<2, char> &>(t).val == 'a', "leaf2");
  return 0;
}
