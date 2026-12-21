// N5008 [temp.param]/18: a template parameter pack of a function template
// need not be the last template parameter -- it may be followed by further
// template parameters provided they are deducible from the
// parameter-type-list or have default template arguments.  Here `first` has
// a parameter pack `W` followed by a defaulted parameter `X`:
//
//   template <class U, class... W, class X = void> int first(U, W...);
//
// A call `first(5, 6, 7)` deduces U=int, W={int,int}, and X=void (its
// default), and returns the first argument.
//
// Once the non-empty pack `W` is expanded, the deduced template-argument list
// has more entries than there are template parameters, so the trailing
// parameter `X` must still be lined up with its (defaulted) argument;
// deduction, default arguments, the expansion of the function parameter pack
// and a trailing parameter's `sizeof...` default must not assume that the
// pack is the last template parameter.  libstdc++'s std::make_tuple /
// std::_Tuple_impl select forwarding constructors whose template parameter
// list is `<class _UHead, class... _UTail, class = enable_if_t<...>>` -- a
// parameter after a pack.
// assertion "WRONG" must FAIL (non-vacuity).

extern "C" void __CPROVER_assert(int, const char *);

template <class U, class... W, class X = void>
int first(U u, W...)
{
  return u;
}

int main()
{
  __CPROVER_assert(
    first(5, 6, 7) == 5,
    "template parameter following a parameter pack: value deduced/returned");
  __CPROVER_assert(first(5, 6, 7) != 5, "WRONG must FAIL");
  return 0;
}
