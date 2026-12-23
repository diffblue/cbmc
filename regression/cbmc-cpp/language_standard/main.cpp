// --cpp14, --cpp17, --cpp20, --cpp23 and --cpp26 select the C++ standard that
// cbmc preprocesses and parses with. Each desc defines PREVIOUS and LATEST, the
// values of __cplusplus for the previous standard and for the selected one.
// Provisional modes, which cbmc uses for compatibility with older compilers,
// report values in between (e.g., 201709L for GCC 9's C++20, 202100L for GCC
// 11's C++23).

#ifndef _MSC_VER
static_assert(
  __cplusplus > PREVIOUS && __cplusplus <= LATEST,
  "__cplusplus is that of the selected standard");
#else
// cl's _MSVC_LANG is the value of the standard that /std selects (201402L, its
// default, without /std), and a higher, unspecified one for /std:c++latest,
// with which cbmc preprocesses C++23; with /Zc:__cplusplus, __cplusplus has
// the same value (otherwise 199711L for every standard)
static_assert(
  _MSVC_LANG > PREVIOUS && (LATEST > 202002L || _MSVC_LANG <= LATEST),
  "_MSVC_LANG is that of the selected standard");
static_assert(
  __cplusplus == _MSVC_LANG,
  "__cplusplus is that of the selected standard");
#endif

int main()
{
  // a keyword since C++11
  int *p = nullptr;
  __CPROVER_assert(p == 0, "p is null");
  return 0;
}
