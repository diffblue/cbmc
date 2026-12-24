// Per [basic.scope.temp] and [temp.variadic]/8: a template parameter
// pack's short name used inside a template refers to THAT template's
// pack.  Different templates may declare pack parameters with the same
// short name; they are distinct entities.
//
// Different templates on the instantiation stack may therefore have packs
// with the same short name.  When the outer template on the stack has an
// empty pack named `_Types` and the inner template has a non-empty pack also
// named `_Types`, the inner template's function parameter that references
// its local `_Types` has the inner pack's length.
//
// This reduction mirrors MSVC's `_Construct_in_place` called from inside
// `vector::_Emplace_back_with_unused_capacity` (an outer template
// instantiation whose pack happens to share the short name `_Types`).

// Inner template: takes a value and a variadic pack, and just uses
// _Args' size.  It is called from an outer template that also has a
// pack named _Types.
template <class _Ty, class... _Types>
_Ty inner(_Ty _Obj, _Types... _Args)
{
  (void)sizeof...(_Args);
  return _Obj;
}

// Outer template: has an empty pack called _Types, which must not
// affect the instantiation of inner.
template <class... _Types>
int outer()
{
  // Call inner with a non-empty pack.  The inner's own _Types is
  // non-empty (size 1), but the outer's _Types is empty.
  return inner(1, 2);
}

int main()
{
  int r = outer<>();
  __CPROVER_assert(
    r == 1, "nested pack short-name collision doesn't strip params");
  return 0;
}
