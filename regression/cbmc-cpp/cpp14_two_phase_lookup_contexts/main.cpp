// Ordinary lookup in a template uses the definition context, argument-
// dependent lookup also the instantiation context.
int h(double)
{
  return 1;
}
namespace n
{
struct S
{
};
} // namespace n
template <class T>
int f(T t)
{
  return h(t);
}
// found by argument-dependent lookup at the point of instantiation
namespace n
{
int h(S)
{
  return 3;
}
} // namespace n
template <class T>
struct C
{
  int m(T t)
  {
    return h(t);
  }
  int o(T t);
};
template <class T>
int C<T>::o(T t)
{
  return h(t);
}
int h(int)
{
  return 2;
}
template <class T>
int late(T t)
{
  return h(t);
}
// eager conversion: deduced return type, the definition after h(char)
template <class T>
auto g(T t);
template <class T>
int calls_g(T t)
{
  return g(t);
}
int h(char)
{
  return 4;
}
template <class T>
auto g(T t)
{
  return h(t);
}
struct G
{
};
template <class T>
int op(T a, T b)
{
  return a == b;
}
bool operator==(G, G)
{
  return true;
}
int main()
{
  __CPROVER_assert(f(0) == 1, "ordinary lookup at the definition");
  __CPROVER_assert(f(n::S{}) == 3, "ADL at the instantiation");
  C<int> c;
  __CPROVER_assert(c.m(0) == 1, "member defined in the class");
  __CPROVER_assert(c.o(0) == 1, "member defined out of line");
  __CPROVER_assert(late(0) == 2, "declared before the definition");
  __CPROVER_assert(calls_g('a') == 4, "eagerly converted specialization");
  __CPROVER_assert(op(G{}, G{}) == 1, "operator found by ADL");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
