// A class-template partial specialization whose argument pattern is itself a
// nested class-template-id -- `base<holder<T>>` (N5008 [temp.spec.partial]).
// This is the libstdc++ `allocator_traits<allocator<T>>` shape.
//
// Per [temp.spec.partial.match]/2 the specialization matches `base<holder<int>>`
// because `T` can be deduced (T == int), so the instantiation must be generated
// from the partial specialization and expose its member typedef `cp`.
//
// The member is first named through a qualified-id at namespace scope
// (`typedef base<holder<int>>::cp X;`).  Per [temp.inst]/2 the completeness
// of the nested template-id argument `holder<int>` affects the semantics
// here, and [temp.point]/7 requires the instantiation to be the same
// regardless of which context first required it, so this use too selects
// the partial specialization and not the body-less primary template.

template <typename>
struct holder
{
};

template <typename>
struct base;

template <typename T>
struct base<holder<T>>
{
  using cp = T;
  cp value;
};

// Namespace-scope qualified-name use, the first use of base<holder<int>>.
typedef base<holder<int>>::cp X;

int main()
{
  // The member typedef must resolve to `int`.
  X x = 42;
  __CPROVER_assert(x == 42, "member typedef cp resolves to int");

  // The class itself must be the (complete) partial specialization, with its
  // `value` member of type `cp` == int.
  base<holder<int>> b;
  b.value = 7;
  __CPROVER_assert(b.value == 7, "partial specialization body elaborated");
  __CPROVER_assert(sizeof(b.value) == sizeof(int), "cp member has type int");

  return 0;
}
