// The implicit conversion `char[N]` -> `const std::string&` (reference
// binding to a function parameter), when <sstream> is in the translation
// unit.
//
// Reduced from dog-fooding goto-cc on CBMC's own
// src/util/invariant.h:275
//   void invariant_violated_string(
//     const std::string &file,
//     const std::string &function,
//     int line,
//     const std::string &condition,
//     const std::string &reason);
// PRECONDITION(...) expands to a call to this function with five
// `char[N]` literal arguments.
//
// The converting constructor is libstdc++'s
//   template<typename = _RequireAllocator<_Alloc>>
//   basic_string(const _CharT* __s, const _Alloc& __a = _Alloc());
// -- a member template with a SFINAE guard.  Later libstdc++ headers
// (e.g. <bits/locale_classes.h>, included by <sstream> via <ios>) use
// basic_string<char> again, and the constructor must remain a member of the
// class so that the reference binding has a viable converting constructor
// ([over.ics.ref], [dcl.init.ref]).

#include <sstream>
#include <string>

void take(const std::string &a, const std::string &b);

void take(const std::string &a, const std::string &b)
{
  (void)a;
  (void)b;
}

int main()
{
  take("hello", "world");
  return 0;
}
