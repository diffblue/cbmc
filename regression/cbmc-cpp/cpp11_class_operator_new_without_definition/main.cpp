// A class-specific placement operator new that is declared but not defined in
// this translation unit.
struct alloc_marker
{
};
static int ctor_calls;
struct S
{
  void *operator new(decltype(sizeof 0) s, alloc_marker);
  S()
  {
    ++ctor_calls;
  }
};
// the definition is in another translation unit
#ifndef __CPROVER__
static long pool[8];
void *S::operator new(decltype(sizeof 0), alloc_marker)
{
  return pool;
}
#endif
int main()
{
  new(alloc_marker{}) S;
  __CPROVER_assert(ctor_calls == 1, "the constructor ran");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
