// std::string characters are initialised on construction.
//
// libstdc++ ships std::__cxx11::basic_string<char> as an explicit
// instantiation declaration (`extern template class basic_string<char>;`).
// Its inline character-copy helpers (basic_string<char>::_S_copy_chars ->
// _S_copy) must still be instantiated when odr-used: N5008 [temp.inst]/4 and
// Note 4 (an inline member that is the subject of an explicit instantiation
// declaration must still be implicitly instantiated when odr-used).  If
// their bodies are discarded, the copy is a no-op: the LENGTH is stored
// correctly but the CHARACTERS are left non-deterministic, and the
// per-character assertions below fail.

#include <string>

int main()
{
  std::string s = "ab";

  __CPROVER_assert(s.size() == 2, "size() == 2");
  __CPROVER_assert(s[0] == 'a', "s[0] == 'a'");
  __CPROVER_assert(s[1] == 'b', "s[1] == 'b'");

  return 0;
}
