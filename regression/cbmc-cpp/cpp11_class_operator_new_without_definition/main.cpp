// A class-specific placement operator new that is declared but not defined in
// this translation unit.
struct alloc_marker
{
};
static int ctor_calls;
struct base
{
  void *operator new(decltype(sizeof 0) s, alloc_marker);
  void operator delete(void *);
  int x;
};
struct derived : base
{
  static constexpr alloc_marker marker{};
  int y;
  derived(int v) : y(v)
  {
    ++ctor_calls;
  }
  static derived *create(int v)
  {
    return new(marker) derived(v);
  }
};
// the definitions are in another translation unit
#ifndef __CPROVER__
static long pool[8];
void *base::operator new(decltype(sizeof 0), alloc_marker)
{
  return pool;
}
void base::operator delete(void *)
{
}
#endif
int main()
{
  derived::create(5);
  __CPROVER_assert(ctor_calls == 1, "derived::create ran the constructor");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
