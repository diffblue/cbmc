// A capturing lambda whose body uses another lambda has a closure type, and
// its call operator is found through decltype(&L::operator()) (the shape of
// Catch2's clara::detail::BoundLambda).
template <typename T>
struct is_pointer
{
  static const bool value = false;
};
template <typename T>
struct is_pointer<T *>
{
  static const bool value = true;
};
template <typename T>
bool is_pointer_value(const T &)
{
  return is_pointer<T>::value;
}

template <typename L>
struct traits : traits<decltype(&L::operator())>
{
};
template <typename C, typename R, typename A>
struct traits<R (C::*)(A) const>
{
  typedef A argument_type;
};
template <typename L>
int invoke(L const &lambda)
{
  typename traits<L>::argument_type argument = 3;
  return lambda(argument);
}

// in a member function, the nested lambda calls a member function of the
// class, not of the enclosing lambda's closure
struct M
{
  int base = 10;
  int g(int x) const
  {
    return base + x;
  }
  int f() const
  {
    auto outer = [&](int x)
    {
      auto inner = [&]() { return g(x); };
      return inner();
    };
    return outer(1);
  }
};

int main()
{
  int seen = 0;
  auto const nested = [&](int x)
  {
    auto doubled = [&]() { return 2 * x; }();
    seen = doubled;
    return doubled + 1;
  };
  __CPROVER_assert(!is_pointer_value(nested), "a closure");
  __CPROVER_assert(invoke(nested) == 7 && seen == 6, "invoked");
  M m;
  __CPROVER_assert(m.f() == 11, "member function context");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
