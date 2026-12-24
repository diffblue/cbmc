// N5008 [temp.deduct.type]/8 (P has the form TT<T>): the
// template-template-parameter is deduced to the TEMPLATE the argument
// was instantiated from, NOT to the argument instance.  Every body use
// of the parameter (`_Alloc<_Up>`) therefore takes its own arguments:
// R<allocator<int>, char>::type is allocator<char> (x.v is 1 byte),
// not allocator<int>.  This is libc++/libstdc++'s allocator_traits
// rebind chain (std::set's __tree::__pair1_ member type), in strict
// C++11.
extern "C" void __CPROVER_assert(bool, const char *);
template <class, class>
struct R;
template <template <class> class _Alloc, class _Tp, class _Up>
struct R<_Alloc<_Tp>, _Up>
{
  typedef _Alloc<_Up> type;
};
template <class T>
struct allocator
{
  T v;
};
int main()
{
  typename R<allocator<int>, char>::type x;
  __CPROVER_assert(sizeof(x.v) == 1, "resolved");
  return 0;
}
