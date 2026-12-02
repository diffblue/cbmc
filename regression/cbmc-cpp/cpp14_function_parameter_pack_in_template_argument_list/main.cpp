// A pack expansion over a function parameter pack in a template argument list
// (`f<decltype(vs)...>()', [temp.variadic]/5) expands to one template argument
// per element, in order.
template <class T>
struct remove_ref
{
  typedef T type;
};
template <class T>
struct remove_ref<T &>
{
  typedef T type;
};
template <class T>
T &&fwd(typename remove_ref<T>::type &t)
{
  return static_cast<T &&>(t);
}

// the sizes of the type arguments as decimal digits: <char, int> gives 14
template <class... Ws>
constexpr int code()
{
  int sizes[] = {0, int(sizeof(Ws))...};
  int r = 0;
  for(int s : sizes)
    r = r * 10 + s;
  return r;
}

template <int... Is>
constexpr int sum()
{
  int values[] = {0, Is...};
  int r = 0;
  for(int v : values)
    r += v;
  return r;
}

template <class... Vs>
int plain(Vs... vs)
{
  return code<decltype(vs)...>();
}

template <class... Vs>
int between(Vs &&...vs)
{
  return code<long, decltype(fwd<Vs>(vs))..., short>();
}

template <class... Vs>
int twice(Vs... vs)
{
  return code<decltype(vs)..., decltype(vs)...>();
}

template <class... Vs>
int non_type(Vs... vs)
{
  return sum<sizeof(vs)...>();
}

template <class T>
struct outer
{
  template <class... Vs>
  int member(Vs... vs)
  {
    return code<T, decltype(vs)...>();
  }
};

struct box
{
  char c;
  short s;
};

struct holder
{
  box b;
  box &as_base() &
  {
    return b;
  }
  const box &as_base() const &
  {
    return b;
  }
};

struct visitation
{
  template <class F, class... Vs>
  static constexpr int visit_at(int i, F &&, Vs &&...vs)
  {
    // a private member template declared later in the class
    constexpr auto d = make_d<F &&, decltype(fwd<Vs>(vs).as_base())...>();
    return d + i;
  }

private:
  template <class F, class V, class... Ws>
  static constexpr int make_d()
  {
    return 100 * int(sizeof...(Ws)) + int(sizeof(V));
  }
};

int main()
{
  char c = 1;
  int i = 2;
  long l = 3;
  holder h;
  const holder ch{};
  outer<short> o;
  auto lambda = [](auto... xs) { return code<decltype(xs)...>(); };
  __CPROVER_assert(plain(c, i, l) == 148, "three elements in order");
  __CPROVER_assert(plain(i) == 4, "one element");
  __CPROVER_assert(between(c, i) == 8142, "between other arguments");
  __CPROVER_assert(between() == 82, "an empty expansion");
  __CPROVER_assert(twice(c, l) == 1818, "two expansions of one pack");
  __CPROVER_assert(non_type(c, l, c) == 10, "non-type template arguments");
  __CPROVER_assert(o.member(c, l) == 218, "member of a class template");
  __CPROVER_assert(lambda(l, c) == 81, "generic lambda");
  __CPROVER_assert(
    visitation::visit_at(
      1, [](auto &, auto &&) {}, h, ch, h) == 205,
    "a member template declared later");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
