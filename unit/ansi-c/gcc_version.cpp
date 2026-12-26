/*******************************************************************\

Module: Unit tests for gcc_versiont

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for gcc_versiont

#include <ansi-c/gcc_version.h>
#include <testing-utils/use_catch.h>

TEST_CASE(
  "gcc_versiont maps __STDC_VERSION__ to a C standard",
  "[core][ansi-c][gcc_version]")
{
  using c_standardt = configt::ansi_ct::c_standardt;

  // C90 does not define __STDC_VERSION__, which then remains unexpanded
  CHECK(gcc_versiont::c_standard("__STDC_VERSION__") == c_standardt::C89);
  CHECK(gcc_versiont::c_standard("") == c_standardt::C89);
  // C90 with amendment 1 (-std=iso9899:199409)
  CHECK(gcc_versiont::c_standard("199409L") == c_standardt::C89);

  // the values of the standards
  CHECK(gcc_versiont::c_standard("199901L") == c_standardt::C99);
  CHECK(gcc_versiont::c_standard("201112L") == c_standardt::C11);
  CHECK(gcc_versiont::c_standard("201710L") == c_standardt::C17);
  CHECK(gcc_versiont::c_standard("202311L") == c_standardt::C23);

  // provisional modes select the standard they precede: c1x with GCC 4.6,
  // c2x with GCC 9 to 14 and with Clang 17
  CHECK(gcc_versiont::c_standard("201000L") == c_standardt::C11);
  CHECK(gcc_versiont::c_standard("202000L") == c_standardt::C23);

  // modes newer than C23 (c2y with Clang 19 and 21, and with GCC 15 and 16)
  CHECK(gcc_versiont::c_standard("202400L") == c_standardt::C23);
  CHECK(gcc_versiont::c_standard("202500L") == c_standardt::C23);

  // without the suffix L
  CHECK(gcc_versiont::c_standard("201710") == c_standardt::C17);
}

TEST_CASE(
  "gcc_versiont maps __cplusplus to a C++ standard",
  "[core][ansi-c][gcc_version]")
{
  using cpp_standardt = configt::cppt::cpp_standardt;

  // the values of the standards
  CHECK(gcc_versiont::cpp_standard("199711L") == cpp_standardt::CPP98);
  CHECK(gcc_versiont::cpp_standard("201103L") == cpp_standardt::CPP11);
  CHECK(gcc_versiont::cpp_standard("201402L") == cpp_standardt::CPP14);
  CHECK(gcc_versiont::cpp_standard("201703L") == cpp_standardt::CPP17);
  CHECK(gcc_versiont::cpp_standard("202002L") == cpp_standardt::CPP20);
  CHECK(gcc_versiont::cpp_standard("202302L") == cpp_standardt::CPP23);

  // provisional modes select the standard they precede: c++1z with GCC 5 and
  // 6, c++2a with GCC 9, c++2b with GCC 11 to 13
  CHECK(gcc_versiont::cpp_standard("201500L") == cpp_standardt::CPP17);
  CHECK(gcc_versiont::cpp_standard("201709L") == cpp_standardt::CPP20);
  CHECK(gcc_versiont::cpp_standard("202100L") == cpp_standardt::CPP23);

  // c++26 with GCC 14 and later, and modes newer than C++26
  CHECK(gcc_versiont::cpp_standard("202400L") == cpp_standardt::CPP26);
  CHECK(gcc_versiont::cpp_standard("202900L") == cpp_standardt::CPP26);

  // without the suffix L
  CHECK(gcc_versiont::cpp_standard("201703") == cpp_standardt::CPP17);

  // no integer constant, e.g., as __cplusplus is not defined
  CHECK(gcc_versiont::cpp_standard("__cplusplus") == cpp_standardt::CPP98);
  CHECK(gcc_versiont::cpp_standard("") == cpp_standardt::CPP98);
}
