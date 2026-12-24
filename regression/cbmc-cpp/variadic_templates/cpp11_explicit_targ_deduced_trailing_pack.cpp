// N5008 [temp.arg.explicit]/3 + [temp.deduct.call]/3: a function template
// called with an explicit leading template argument and a trailing template
// parameter pack deduced from the call arguments must instantiate with the
// pack bound to exactly the supplied trailing arguments.
//
// Here `invoke_r<int>(fp, 2, 3)` fixes R=int explicitly and deduces F (from fp)
// and the pack A (from 2, 3).  The correct instantiation is
// `invoke_r<int, int(*)(int,int), int, int>` with signature
// `int(int(*)(int,int), int&&, int&&)`.
//
// The function parameter pack must be sized by the deduced pack, not by the
// number of template parameters: counting the template parameters that are
// not function parameters (the explicit R) would give three `int&&`
// parameters instead of two, a candidate of the wrong arity, and a call that
// matches nothing.
//
// This is the function-template analogue of the class-template-partial-spec
// "pack after fixed arguments" case (cpp11_partial_spec_pack_after_fixed) and
// the shape of multi-argument std::function's _M_invoke/__invoke_r dispatch
// (a partial-spec-class method body calling such a nested template).
//
// Header-free and non-vacuous (assertion 2 must FAIL).

extern "C" void __CPROVER_assert(int, const char *);

template <class R, class F, class... A>
R invoke_r(F f, A &&...a)
{
  return f(static_cast<A &&>(a)...);
}

int add(int a, int b)
{
  return a + b;
}

int main()
{
  int (*fp)(int, int) = add;
  int r = invoke_r<int>(fp, 2, 3); // explicit R, deduce F + trailing pack A
  __CPROVER_assert(
    r == 5, "explicit-targ + deduced trailing pack instantiates");
  __CPROVER_assert(r == 0, "WRONG must FAIL");
  return 0;
}
