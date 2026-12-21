// N5008 [temp.variadic]/6.5 + [dcl.init.aggr]: a variadic function template
// whose body expands a pack of CALLS inside a BRACED (aggregate) initializer:
//   template <class... E> box mk(E&&... e) { return box{fwd(e)...}; }
//
// The pack expansion inside the braced / aggregate initializer must expand to
// one call per element (`fwd(e$0), fwd(e$1)`), as inside a function-call
// argument list, not to a single `fwd(e$0, e$1)`.
//
// g++ compiles and runs {10, 20, 30}; clang++ accepts.  Non-vacuous: the result
// is a concrete function of the forwarded arguments.

extern "C" void __CPROVER_assert(int, const char *);

struct box2
{
  int a, b;
};

struct box3
{
  int a, b, c;
};

template <class T>
T &&fwd(T &x)
{
  return static_cast<T &&>(x);
}

template <class... E>
box2 mk2(E &&...e)
{
  return box2{fwd(e)...};
}

template <class... E>
box3 mk3(E &&...e)
{
  return box3{fwd(e)...};
}

int main()
{
  auto b = mk2(10, 20);
  __CPROVER_assert(b.a == 10 && b.b == 20, "arity 2: {10,20}");
  auto c = mk3(10, 20, 30);
  __CPROVER_assert(c.a == 10 && c.b == 20 && c.c == 30, "arity 3: {10,20,30}");
  return 0;
}
