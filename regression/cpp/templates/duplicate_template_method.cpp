// Instantiating S<const int> declares two member functions f with the same
// parameter type (pointer and const_pointer are both const int *).  The
// declarations of a class template's members are instantiated with the
// class ([temp.inst]/3), so the instantiation declares f twice and the
// program is ill-formed ([basic.scope.scope]/4, [over.load]); g++ and
// clang++ reject it.
template <typename T>
struct S
{
  typedef T *pointer;
  typedef const T *const_pointer;

  void f(pointer p)
  {
  }
  void f(const_pointer p)
  {
  }
};

int main()
{
  S<const int> s;
  const int *p = 0;
  s.f(p);
  return 0;
}
