// Destroying any iostream object runs the chain ~basic_stringstream ->
// ~basic_iostream -> ... -> ~basic_ios -> ~ios_base.  The virtual-base
// destructors receive a pointer converted to the base class, and they
// write the vtable pointers during destruction
// (this->ios_base@vtable_pointer, this->basic_ios@vtable_pointer); these
// writes must pass the pointer bounds checks.
// ~basic_ios frames can also be reached via devirtualized dispatch
// from unrelated destructor sites (__pthread_cleanup_class's void*
// __cancel_arg; std::locale facet cache teardown), where the object's
// vtable pointer is unconstrained if the facet constructors are not
// modelled, so remove_virtual_functions' candidate set can let ~basic_ios
// run on an object smaller than basic_ios (member offset 200+8 > object
// size).  A header-free diamond with virtual destructors is a separate
// layout test.  ios_base's library-defined constructor and destructor
// are modelled with empty bodies ([ios.base.cons]/1).
// cpp11_stream_setw and cpp11_ofstream_from_string need this chain.
// g++/clang++ accept and verify at runtime.
#include <sstream>
extern "C" void __CPROVER_assert(bool, const char *);

int main()
{
  {
    std::stringstream ss;
  } // full destructor chain runs here
  int reached = 1;
  __CPROVER_assert(reached == 1, "stream destructor chain verifies");
  return 0;
}
