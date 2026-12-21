// N5008 [temp.mem.class], [class.nest]: the out-of-line definition of a
// nested class's constructor inside a class template
// (Outer<T>::sentry::sentry) defines the constructor of the member class of
// each instantiation, here Outer<int>::sentry.  The shape of libc++
// basic_ostream's sentry.  Header-free; g++ and clang++ run it clean.

extern "C" void __CPROVER_assert(bool, const char *);
template <class T>
struct Outer
{
  struct sentry
  {
    sentry(Outer &o);
    bool ok_;
  };
  int v;
};
template <class T>
Outer<T>::sentry::sentry(Outer<T> &o) : ok_(false)
{
  if(o.v)
    ok_ = true;
}
int main()
{
  Outer<int> o;
  o.v = 1;
  Outer<int>::sentry s(o);
  __CPROVER_assert(s.ok_, "nested out-of-line ctor ran");
  return 0;
}
