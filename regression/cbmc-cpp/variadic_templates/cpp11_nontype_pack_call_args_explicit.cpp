// N5008 [temp.variadic]/5-6: a NON-type parameter pack expanded as CALL
// ARGUMENTS -- `add(I...)` -- expands to one argument per pack element, both in
// a function-template body and inside a `decltype` return type.  This is the
// call-argument analogue of the type-pack `f(T{}...)` and the value-pack
// `f(args...)` expansions.
//
// The non-type pack's element values must be substituted into the call, in
// the body and in the decltype operand; otherwise `add(I...)` produces a
// nondeterministic result.  This is the explicitly-argumented core of
// std::apply's `__invoke(f, get<I>(t)...)` helper.
//
// Non-vacuous: every assertion checks a concrete sum of the pack values.

extern "C" void __CPROVER_assert(int, const char *);

int add(int a, int b)
{
  return a + b;
}

int add3(int a, int b, int c)
{
  return a + b + c;
}

// non-type pack in a plain function-template body
template <int... I>
int body()
{
  return add(I...);
}

// non-type pack inside a decltype return type (+ body)
template <int... I>
auto dt() -> decltype(add(I...))
{
  return add(I...);
}

template <int... I>
int body3()
{
  return add3(I...);
}

int main()
{
  __CPROVER_assert(body<1, 2>() == 3, "body: add(1,2)==3");
  __CPROVER_assert(dt<10, 20>() == 30, "decltype-return: add(10,20)==30");
  __CPROVER_assert(body3<1, 2, 3>() == 6, "body: add3(1,2,3)==6");
  return 0;
}
