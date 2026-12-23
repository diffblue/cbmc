// Instantiating std::pair<int, int> elaborates the class body, including
// the signatures of its member function templates.
//
// libstdc++'s `std::pair<_T1, _T2>` defines several constructor
// templates whose signatures reference the function template's own
// parameters (e.g. `pair(const pair<_U1, _U2>& __p)` where _U1 and
// _U2 belong to the constructor template, not to the enclosing
// class).  Implicitly instantiating the class instantiates the
// declarations of these member templates ([temp.inst]), in which the
// constructor template's own parameters stay dependent; the class
// instantiation completes and the user's `std::pair<int, int> p;`
// declaration stays in main's goto program.

#include <utility>

int main()
{
  std::pair<int, int> p;
  return 0;
}
