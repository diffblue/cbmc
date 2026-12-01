// A partial specialization for a function type, or a pointer to member
// function, with one parameter is more specialized than one with a function
// parameter pack (the shape of Catch2's UnaryLambdaTraits).
template <typename T, typename U>
struct same
{
  static const bool value = false;
};
template <typename T>
struct same<T, T>
{
  static const bool value = true;
};

template <typename T>
struct fn
{
  static const int kind = 0;
};
template <typename R, typename... A>
struct fn<R(A...)>
{
  static const int kind = 1;
};
template <typename R, typename A>
struct fn<R(A)>
{
  static const int kind = 2;
};

template <typename L>
struct traits : traits<decltype(&L::operator())>
{
};
template <typename C, typename R, typename... A>
struct traits<R (C::*)(A...) const>
{
  static const bool unary = false;
};
template <typename C, typename R, typename A>
struct traits<R (C::*)(A) const>
{
  static const bool unary = true;
  typedef A argument_type;
  typedef R result_type;
};

struct F
{
  void operator()(int) const
  {
  }
};
struct G
{
  void operator()(int, char) const
  {
  }
};

int main()
{
  auto l = [](long x) { return x + 1; };
  __CPROVER_assert(fn<void(int)>::kind == 2, "function type, one parameter");
  __CPROVER_assert(fn<void(int, int)>::kind == 1, "function type, two");
  __CPROVER_assert(traits<F>::unary, "pointer to member, one parameter");
  __CPROVER_assert(!traits<G>::unary, "pointer to member, two parameters");
  __CPROVER_assert(
    traits<decltype(l)>::unary &&
      same<traits<decltype(l)>::argument_type, long>::value &&
      same<traits<decltype(l)>::result_type, long>::value,
    "closure type");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
