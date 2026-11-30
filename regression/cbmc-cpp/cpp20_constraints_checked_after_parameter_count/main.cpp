// N5008 [over.match.viable]/2-3: first, a viable function has enough
// parameters to agree in number with the arguments; second, its
// constraints are satisfied.  The constructor template S(I, I) cannot take
// one argument, so for the conversion of an It to `const S &' in `a == b'
// its constraint fwd<I> is not checked -- checking it would need eq<It>,
// which is being checked.  (With a constructor S(I), g++ and clang++ report
// that the satisfaction of eq<It> depends on itself.)
template <class T>
concept eq = requires(const T &a, const T &b) { a == b; };

template <class T>
concept fwd = eq<T>;

struct S
{
  template <fwd I>
  S(I, I)
  {
  }
};

bool operator==(const S &, int);

struct It
{
  bool operator==(const It &) const
  {
    return true;
  }
};

static_assert(eq<It>, "equality comparable");
static_assert(fwd<It>, "forward");

template <class T>
int none(void)
{
  return 1;
}
template <class T>
int vararg(T, ...)
{
  return 2;
}
template <class T>
int defaulted(T, int = 3)
{
  return 3;
}
template <class... T>
int pack(T...)
{
  return sizeof...(T);
}
template <class... T>
int forward_all(T... t)
{
  return pack(t...);
}

int main()
{
  It a, b;
  __CPROVER_assert(a == b, "the member operator==");
  __CPROVER_assert(none<int>() == 1, "(void)");
  __CPROVER_assert(vararg(1) == 2 && vararg(1, 2, 3) == 2, "an ellipsis");
  __CPROVER_assert(defaulted(1) == 3 && defaulted(1, 2) == 3, "a default");
  __CPROVER_assert(pack() == 0 && pack(1, 2) == 2, "a pack");
  __CPROVER_assert(forward_all(1, 2, 3) == 3, "a pack expansion argument");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
