// Type traits and offsetof on class template specializations that are only
// named by typedefs
template <int N>
struct X final
{
  int a;
  int b;
};
template <int N>
struct Y
{
  virtual ~Y()
  {
  }
};
typedef X<1> T1;
typedef X<2> T2;
typedef Y<3> T3;
typedef X<4> T4;
typedef Y<5> T5;
int main()
{
  __CPROVER_assert(__is_final(T1), "is_final");
  __CPROVER_assert(__is_trivial(T2), "is_trivial");
  __CPROVER_assert(__has_virtual_destructor(T3), "has_virtual_destructor");
  __CPROVER_assert(__builtin_offsetof(T4, b) == 4, "offsetof");
  __CPROVER_assert(!__is_trivially_copyable(T5), "is_trivially_copyable");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
