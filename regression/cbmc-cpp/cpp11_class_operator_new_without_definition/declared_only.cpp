// A class-specific operator delete, and a function called in the initializer
// of an array new-expression, both declared but not defined in this
// translation unit.
static int deletes;
struct S
{
  int x;
  void operator delete(void *p);
};
int make();
// the definitions are in another translation unit
#ifndef __CPROVER__
void S::operator delete(void *p)
{
  ++deletes;
  ::operator delete(p);
}
int make()
{
  return 1;
}
#endif
int main()
{
  S *s = new S;
  delete s;
  int *a = new int[2]{make(), make()};
  delete[] a;
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
