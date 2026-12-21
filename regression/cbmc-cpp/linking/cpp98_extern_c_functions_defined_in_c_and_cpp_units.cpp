// N5008 [dcl.link]/1, /10: a function with C language linkage can be
// defined in C and called from C++, or defined in C++ and called from C.
// The definition's language decides what the function's code means:
// C++14 [expr.shift]/2 (CWG 1457) defines 1 << 31 (2^31 is representable
// in unsigned int), C11 6.5.7/4 does not (2^31 is not representable in int).
extern "C" void __CPROVER_assert(bool, const char *);
// defined in cpp98_extern_c_functions_defined_in_c_and_cpp_units-c_unit.c
extern "C" int c_shift(int x);
extern "C" int call_cpp_shift(void);
// declared in cpp98_extern_c_functions_defined_in_c_and_cpp_units-c_unit.c
extern "C" int cpp_shift(int x)
{
  return x << 31;
}
int main()
{
  __CPROVER_assert(cpp_shift(1) < 0, "C++ definition");
  __CPROVER_assert(call_cpp_shift() < 0, "C++ definition called from C");
  __CPROVER_assert(c_shift(0) == 0, "C definition");
  c_shift(1);
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
