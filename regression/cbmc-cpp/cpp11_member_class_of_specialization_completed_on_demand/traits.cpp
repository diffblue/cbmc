// Type traits on member classes of class template specializations
template <int N>
struct O
{
  struct M
  {
    int a;
    virtual ~M()
    {
    }
  };
  struct E
  {
  };
  struct P
  {
    int a;
    int b;
  };
  struct F final
  {
  };
  struct C
  {
    C(int)
    {
    }
    C &operator=(const C &) = delete;
  };
  struct A
  {
    virtual void f() = 0;
  };
};
#define T2(n, trait, yes, no)                                                  \
  __CPROVER_assert(trait(O<n>::yes), #trait " true");                          \
  __CPROVER_assert(!trait(O<n + 100>::no), #trait " false")
int main()
{
  T2(1, __is_polymorphic, M, P);
  T2(2, __is_empty, E, P);
  T2(3, __is_pod, P, M);
  T2(4, __is_trivially_copyable, P, M);
  T2(5, __is_final, F, P);
  T2(6, __has_virtual_destructor, M, P);
  T2(7, __is_standard_layout, P, M);
  T2(8, __is_trivial, P, M);
  T2(9, __has_trivial_destructor, P, M);
  T2(10, __is_aggregate, P, C);
  T2(11, __is_abstract, A, P);
  T2(12, __is_literal_type, P, M);
  T2(13, __has_trivial_constructor, P, C);
  T2(14, __has_trivial_copy, P, M);
  T2(15, __has_trivial_assign, P, M);
  T2(16, __has_unique_object_representations, P, M);
  __CPROVER_assert(__is_constructible(O<17>::C, int), "is_constructible true");
  __CPROVER_assert(!__is_constructible(O<117>::C), "is_constructible false");
  __CPROVER_assert(
    __is_assignable(O<18>::P &, const O<18>::P &), "is_assignable true");
  __CPROVER_assert(
    !__is_assignable(O<118>::C &, const O<118>::C &), "is_assignable false");
  __CPROVER_assert(
    __is_trivially_constructible(O<19>::P), "trivially_constructible true");
  __CPROVER_assert(
    !__is_trivially_constructible(O<119>::M), "trivially_constructible false");
  __CPROVER_assert(
    __is_nothrow_constructible(O<20>::P), "nothrow_constructible true");
  __CPROVER_assert(
    __is_trivially_assignable(O<21>::P &, const O<21>::P &),
    "trivially_assignable true");
  __CPROVER_assert(
    !__is_trivially_assignable(O<121>::M &, const O<121>::M &),
    "trivially_assignable false");
  __CPROVER_assert(__is_convertible(int, O<22>::C), "is_convertible true");
  __CPROVER_assert(!__is_convertible(int, O<122>::P), "is_convertible false");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
