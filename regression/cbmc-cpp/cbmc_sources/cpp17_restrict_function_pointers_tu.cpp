// Dog-food test: CBMC's own
// src/goto-programs/restrict_function_pointers.cpp (named on the
// options line) must convert.  merge_function_pointer_restrictions'
// `result.emplace(restriction.first, restriction.second)` instantiates
// unordered_map<irep_idt, unordered_set<irep_idt>>::emplace with
// <dstringt, unordered_set>, and the TU constructs
// std::ofstream{std::string}.  The emplace shape alone (same typedef,
// same loop, fresh TU) lacks this TU's earlier content (json/options/
// goto_model headers), so this test names the real source file.  See
// the desc: std::__shared_count's constructor template must not be
// instantiated for std::nullptr_t.
extern "C" void __CPROVER_assert(bool, const char *);

int main()
{
  int reached = 1;
  __CPROVER_assert(reached == 1, "restrict_function_pointers converts");
  __CPROVER_assert(reached == 2, "WRONG (must FAIL)");
  return 0;
}
