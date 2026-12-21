// N5008 [expr.static.cast]/13, [conv.qual]: a prvalue of type "pointer to cv1
// void" can be static_cast to "pointer to cv2 T" when cv2 is at least as
// cv-qualified as cv1 (it does not cast away constness).  This holds when T is
// a function pointer, so the pointee is a (const) function pointer:
//   const void* -> const FP*   where FP = int(*)(int)
//
// The target pointee `const FP' is itself a pointer (to a function), so the
// target type has more pointer levels than `const void*'; the cv-qualifiers
// of the two pointees still compare as const against const, and the cast
// does not cast away constness.  This underlies libstdc++ std::function's
// _Function_base::_Base_manager::_M_get_pointer
// (`__source._M_access<_Functor*>()`).
//
// Header-free and non-vacuous (assertion 2 must FAIL).

extern "C" void __CPROVER_assert(int, const char *);

typedef int (*FP)(int);

int main()
{
  const void *v = 0;
  const FP *p = static_cast<const FP *>(v);
  __CPROVER_assert(p == 0, "static_cast void* -> const function-pointer*");
  __CPROVER_assert(p != 0, "WRONG must FAIL");
  return 0;
}
