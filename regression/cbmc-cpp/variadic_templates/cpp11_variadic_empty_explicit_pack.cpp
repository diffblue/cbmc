// N5008 [temp.arg.explicit]/4: a trailing template parameter pack not otherwise
// deduced is deduced as an empty sequence.  So `make_box<>()` deduces the pack
// E as empty, returns `box<>` and `arity(make_box<>())` is 0.  g++ and clang++
// accept this and compute 0.
//
// The empty explicit template argument pack must also be resolved when the
// return type is a non-bare pack expansion
// (`box<typename identity<E>::type...>`); otherwise `make_box<>()` is dropped
// from the candidate set, leaving the call with no viable function
// ([over.match.general]/3).  The non-empty cases are covered by
// cpp11_variadic_member_alias_pack.

template <class T>
struct identity
{
  using type = T;
};

template <class... E>
struct box
{
};

template <class... E>
int arity(box<E...>)
{
  return sizeof...(E);
}

template <class... E>
box<typename identity<E>::type...> make_box()
{
  return {};
}

extern "C" void __CPROVER_assert(int, const char *);

int main()
{
  __CPROVER_assert(arity(make_box<>()) == 0, "empty explicit pack -> arity 0");
  return 0;
}
