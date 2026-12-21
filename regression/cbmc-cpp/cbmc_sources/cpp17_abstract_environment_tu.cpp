// Dog-food test: CBMC's own
// src/analyses/variable-sensitivity/abstract_environment.cpp (named on
// the options line) must convert.  The TU has a static
// std::map<irep_idt, irep_idt> initializer whose braced pairs must not
// bind the comparator parameter, and it instantiates internal
// std::shared_ptr members with untyped braced arguments.  Small
// shared_ptr<const T> programs (make_shared, copies, empty braced
// returns) do not exercise the same context, so this test names the real
// source file.
extern "C" void __CPROVER_assert(bool, const char *);

int main()
{
  int reached = 1;
  __CPROVER_assert(reached == 1, "abstract_environment converts");
  return 0;
}
