/*******************************************************************\

Module: Unit tests for gcc_versiont

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for gcc_versiont

#include <ansi-c/gcc_version.h>
#include <testing-utils/use_catch.h>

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
