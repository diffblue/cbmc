/*******************************************************************\

Module: Unit tests for gcc_versiont

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for gcc_versiont

#include <util/tempdir.h>

#include <ansi-c/gcc_version.h>
#include <testing-utils/use_catch.h>

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <string>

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

#ifndef _WIN32
/// Write a shell script \p name to the directory \p dir that acts as a
/// compiler: it prints \p version (such as "gcc 13 2 1") and the value
/// \p stdc_version of __STDC_VERSION__ when run for the C macros, and the
/// value \p cplusplus of __cplusplus when run with "-x c++". Each run
/// appends a line to the file \p log.
static void write_fake_compiler(
  temp_dirt &dir,
  const std::string &name,
  const std::string &version,
  const std::string &stdc_version,
  const std::string &cplusplus,
  const std::string &log)
{
  const std::string path = dir(name);
  {
    std::ofstream script{path};
    script << "#!/bin/sh\n"
           << "echo run >> '" << log << "'\n"
           << "case \" $* \" in\n"
           << "  *\" c++ \"*) echo 'default_cxx_standard " << cplusplus
           << "' ;;\n"
           << "  *) echo '" << version << "'\n"
           << "    echo 'default_c_standard " << stdc_version << "' ;;\n"
           << "esac\n";
  }
  std::filesystem::permissions(path, std::filesystem::perms::owner_all);
}

/// \return the number of lines of \p log, i.e., the number of runs of the
///   compilers that write_fake_compiler wrote
static std::size_t runs(const std::string &log)
{
  std::ifstream in{log};
  std::size_t lines = 0;
  for(std::string line; std::getline(in, line);)
    ++lines;
  return lines;
}

TEST_CASE(
  "gcc_versiont::get runs a compiler once per search path",
  "[core][ansi-c][gcc_version]")
{
  using c_standardt = configt::ansi_ct::c_standardt;
  using cpp_standardt = configt::cppt::cpp_standardt;
  using flavort = gcc_versiont::flavort;

  // Two directories that hold a compiler of the same name. Their names are
  // unique, so that this test does not see answers that the process stored
  // before.
  temp_dirt gcc_dir{"gcc_version_gcc_XXXXXX"};
  temp_dirt clang_dir{"gcc_version_clang_XXXXXX"};
  const std::string log = gcc_dir("runs.log");
  const std::string compiler = "cbmc-unit-fake-cc";
  const std::string bcc = "cbmc-unit-fake-bcc";
  write_fake_compiler(
    gcc_dir, compiler, "gcc 13 2 1", "201710L", "201703L", log);
  write_fake_compiler(
    clang_dir, compiler, "clang 15 0 7", "201112L", "201402L", log);
  write_fake_compiler(gcc_dir, bcc, "bcc 0 0 0", "__STDC_VERSION__", "", log);

  // restore the search path when leaving the test, also when it fails
  const char *const path_env = std::getenv("PATH");
  struct restore_patht
  {
    bool was_set;
    std::string value;
    ~restore_patht()
    {
      if(was_set)
        setenv("PATH", value.c_str(), 1);
      else
        unsetenv("PATH");
    }
  } const restore_path{path_env != nullptr, path_env ? path_env : ""};
  const std::string gcc_path = gcc_dir.path + ':' + restore_path.value;
  const std::string clang_path = clang_dir.path + ':' + restore_path.value;

  REQUIRE(setenv("PATH", gcc_path.c_str(), 1) == 0);
  gcc_versiont first;
  first.get(compiler);
  CHECK(runs(log) == 2);
  CHECK(first.flavor == flavort::GCC);
  CHECK(first.v_major == 13);
  CHECK(first.v_minor == 2);
  CHECK(first.v_patchlevel == 1);
  CHECK(first.default_c_standard == c_standardt::C17);
  CHECK(first.default_cxx_standard == cpp_standardt::CPP17);

  // the same executable and search path: the same answer, without a run
  gcc_versiont second;
  second.get(compiler);
  CHECK(runs(log) == 2);
  CHECK(second.flavor == first.flavor);
  CHECK(second.v_major == first.v_major);
  CHECK(second.v_minor == first.v_minor);
  CHECK(second.v_patchlevel == first.v_patchlevel);
  CHECK(second.default_c_standard == first.default_c_standard);
  CHECK(second.default_cxx_standard == first.default_cxx_standard);

  // another search path finds another compiler of the same name
  REQUIRE(setenv("PATH", clang_path.c_str(), 1) == 0);
  gcc_versiont third;
  third.get(compiler);
  CHECK(runs(log) == 4);
  CHECK(third.flavor == flavort::CLANG);
  CHECK(third.v_major == 15);
  CHECK(third.v_minor == 0);
  CHECK(third.v_patchlevel == 7);
  CHECK(third.default_c_standard == c_standardt::C11);
  CHECK(third.default_cxx_standard == cpp_standardt::CPP14);

  // Members that the output does not determine get their defaults, also in
  // an object that held other values, so that the stored answer is that of
  // a default-constructed object. This compiler is run once (no C++ macros
  // for BCC) and does not define __STDC_VERSION__.
  REQUIRE(setenv("PATH", gcc_path.c_str(), 1) == 0);
  gcc_versiont reused = first;
  reused.get(bcc);
  CHECK(runs(log) == 5);
  CHECK(reused.flavor == flavort::BCC);
  CHECK(reused.default_c_standard == c_standardt::C89);
  CHECK(reused.default_cxx_standard == cpp_standardt::CPP98);
  gcc_versiont fresh;
  fresh.get(bcc);
  CHECK(runs(log) == 5);
  CHECK(fresh.flavor == flavort::BCC);
  CHECK(fresh.default_c_standard == c_standardt::C89);
  CHECK(fresh.default_cxx_standard == cpp_standardt::CPP98);
}
#endif
