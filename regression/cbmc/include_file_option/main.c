// cbmc --help: "--include file  set include file (C/C++)", like the
// -include option of gcc and clang.  VALUE_FROM_INCLUDE is defined only in
// defs.h, which this file does not include.
int main(void)
{
  __CPROVER_assert(VALUE_FROM_INCLUDE == 3, "macro from the include file");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
