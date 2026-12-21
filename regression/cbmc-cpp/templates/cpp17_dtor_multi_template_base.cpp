// [class.dtor] base-subobject destructor lookup when a class derives
// from two specializations of the same template.
//
// Mirrors the libstdc++ pattern in `_Hashtable_base` (used by
// `std::unordered_map`):
//
//   template<int _Nm, typename _Tp,
//            bool __use_ebo = !__is_final(_Tp) && __is_empty(_Tp)>
//     struct _Hashtable_ebo_helper;
//
//   template<typename _Key, ...>
//     struct _Hash_code_base
//       : private _Hashtable_ebo_helper<1, _Hash>,
//         private _Hashtable_ebo_helper<2, _RangeHash>
//     { ... };
//
// The implicitly-defined destructor of the derived class destroys each
// base subobject, in effect `(*(Base*)this).~Base()` for each base.  The
// name `~Base` is looked up in the class of that base subobject, not in
// the derived class: both bases are specializations of the same template
// and share the unqualified destructor name (`~ebo` here,
// `~_Hashtable_ebo_helper` in libstdc++), so a lookup from the derived
// class would find both destructors and be ambiguous.

template <int N, typename T>
struct ebo
{
  ebo()
  {
  }
  ~ebo()
  {
  }
};

struct empty1
{
};
struct empty2
{
};

// Class derived from two specializations of `ebo` whose destructors
// both have the unqualified name `~ebo` but whose template args differ.
// The explicit default constructor names each base in its mem-initializer
// list, so only the implicit destructor has to find the base-subobject
// members (cpp17_ctor_multi_template_base covers the implicit default
// constructor).
struct base1 : private ebo<1, empty1>, private ebo<2, empty1>
{
  base1() : ebo<1, empty1>{}, ebo<2, empty1>{}
  {
  }
};

// Variant that mirrors libstdc++'s `_Hashtable_base` slightly more
// closely: different second-arg specializations.
struct base2 : private ebo<1, empty1>, private ebo<2, empty2>
{
  base2() : ebo<1, empty1>{}, ebo<2, empty2>{}
  {
  }
};

int main()
{
  base1 b1;
  base2 b2;
  (void)b1;
  (void)b2;
  return 0;
}
