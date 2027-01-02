/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_UTIL_SUFFIX_H
#define CPROVER_UTIL_SUFFIX_H

#include <string_view>

// C++20 will have std::string_view::ends_with.
// The count passed to compare is suffix.size() rather than npos (which
// selects the same characters): with npos, gcc 11 reports a spurious
// -Wstringop-overread ("specified bound 18446744073709551615 exceeds
// maximum object size") on the inlined __builtin_memcmp.
inline bool has_suffix(std::string_view s, std::string_view suffix)
{
  if(suffix.size()>s.size())
    return false;
  return s.compare(s.size() - suffix.size(), suffix.size(), suffix) == 0;
}

#endif // CPROVER_UTIL_SUFFIX_H
