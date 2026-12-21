// [class.base.init] base-subobject constructor lookup when a class
// derives from two specializations of the same template.
//
// Mirrors the libstdc++ pattern:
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
// The implicitly-defined default constructor of the derived class
// default-initializes each base subobject, calling that base's default
// constructor.  Both bases are specializations of `ebo` and so share
// the unqualified name `ebo`; each base subobject must still be
// initialized by the constructor of its own specialization, which is
// not ambiguous.

template <int N, typename T>
struct ebo
{
  ebo()
  {
  }
};

struct empty1
{
};
struct empty2
{
};

// Class derived from two specializations of `ebo` whose constructors
// both have the unqualified name `ebo`.
struct base1 : private ebo<1, empty1>, private ebo<2, empty1>
{
};

// Variant: different second-arg specializations.
struct base2 : private ebo<1, empty1>, private ebo<2, empty2>
{
};

int main()
{
  base1 b1;
  base2 b2;
  (void)b1;
  (void)b2;
  return 0;
}
