// N5008 [expr.prim.fold], [temp.variadic]/9, 14, [dcl.type.decltype]: a
// trailing-return-type `-> decltype((a + ...))' over a function parameter
// pack of two or more elements has the type of the expanded fold; each
// element names a parameter, an lvalue ([expr.prim.id.unqual]/12), so
// `g(a)' with `int g(int &)' is well-formed.  Several function templates
// with packs are declared, and the folds cover by-value parameters,
// forwarding references and a member function template.
extern "C" void __CPROVER_assert(bool, const char *);

int g(int &x)
{
  return x;
}

template <class... A>
auto sum(A... a) -> decltype((a + ...))
{
  return (a + ...);
}

template <class... A>
auto sum_ref(A... a) -> decltype((g(a) + ...))
{
  return (g(a) + ...);
}

template <class... A>
auto sum_fwd(A &&...a) -> decltype((g(a) + ...))
{
  return (g(a) + ...);
}

struct S
{
  template <class... A>
  auto sum(A... a) -> decltype((a + ...))
  {
    return (a + ...);
  }
};

int main()
{
  __CPROVER_assert(sum(1, 2) == 3, "function template");
  __CPROVER_assert(sum_ref(1, 2) == 3, "lvalue parameters");
  int x = 4, y = 5;
  __CPROVER_assert(sum_fwd(x, y) == 9, "forwarding references");
  S s;
  __CPROVER_assert(s.sum(1, 2, 3) == 6, "member function template");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
