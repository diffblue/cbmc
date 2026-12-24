// N5008 [class.base.init]/7 + [dcl.init.aggr]: a mem-initializer whose
// id denotes an AGGREGATE base (here `leaf<_Up>{__u}...` expanded per
// [temp.variadic]/9) initializes the base subobject per [dcl.init] --
// there is no constructor to resolve, also in an instantiated constructor
// TEMPLATE.  Looking for a constructor there fails ("found no match for
// symbol 'leaf'") and drops the body (wrong-code).
extern "C" void __CPROVER_assert(bool, const char *);
template <class _Hp>
struct leaf
{
  _Hp __value_;
};
template <class... _Tp>
struct impl : leaf<_Tp>...
{
  template <class... _Up>
  impl(_Up... __u) : leaf<_Up>{__u}...
  {
  }
};
int main()
{
  impl<char, long> d('a', 2L);
  __CPROVER_assert(
    static_cast<leaf<long> &>(d).__value_ == 2L, "pack aggregate base init");
  return 0;
}
