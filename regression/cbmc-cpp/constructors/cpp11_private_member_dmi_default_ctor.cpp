// N5008 [class.default.ctor]/1-4 + [class.access.general]/1: the
// implicitly-declared default constructor is a PUBLIC member, and the
// member initializations it performs are done in the context of the
// class, where private members are accessible.  So a `class` (private by
// default) holding a member whose type has a DEFAULT MEMBER INITIALIZER
// can be default-constructed.  Reduced from CBMC's own
// src/goto-symex/symex_throw.cpp to these declarations; g++ and clang++
// accept and run it.
extern "C" void __CPROVER_assert(bool, const char *);
struct sharing_mapt
{
  long num = 0;
};
class goto_statet
{
  sharing_mapt propagation;
};
int main()
{
  goto_statet s;
  (void)s;
  __CPROVER_assert(
    1, "class with private DMI-bearing member default-constructs");
  return 0;
}
