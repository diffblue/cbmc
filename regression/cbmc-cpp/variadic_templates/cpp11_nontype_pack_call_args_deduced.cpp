// N5008 [temp.deduct.type] + [temp.variadic]/5-6: a NON-type parameter pack
// DEDUCED from a class-template-id argument (`I` deduced by matching the
// parameter `seq<I...>` against the argument `seq<1,2>`) and then expanded as
// call arguments in the function body (`add(I...)`).
//
// The deduced non-type pack must record its element values, not only its
// size, and the deduced template arguments must keep the full pack (not
// collapse it to a single element); otherwise the call has the wrong arity or
// value.  This is the index_sequence-style deduction at the core of
// std::apply's `__invoke(f, get<I>(t)...)`.
//
// Non-vacuous: the assertions check concrete sums of the deduced values.

extern "C" void __CPROVER_assert(int, const char *);

int add(int a, int b)
{
  return a + b;
}

int add3(int a, int b, int c)
{
  return a + b + c;
}

template <int...>
struct seq
{
};

template <int... I>
int impl(seq<I...>)
{
  return add(I...);
}

template <int... I>
int impl3(seq<I...>)
{
  return add3(I...);
}

int main()
{
  __CPROVER_assert(impl(seq<1, 2>{}) == 3, "deduced add(1,2)==3");
  __CPROVER_assert(impl3(seq<4, 5, 6>{}) == 15, "deduced add3(4,5,6)==15");
  return 0;
}
