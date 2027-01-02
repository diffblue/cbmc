/*******************************************************************\

Module: GCC Mode

Author: Daniel Kroening, 2018

\*******************************************************************/

#include "gcc_version.h"

#include <util/run.h>
#include <util/string2int.h>
#include <util/string_utils.h>
#include <util/tempfile.h>

#include <cctype>
#include <cstdlib>
#include <fstream>
#include <map>
#include <utility>

/// \return the value of the integer constant \p constant, such as 201703L, or
///   0 when it is none, e.g., as it names an undefined macro
static long integer_constant(const std::string &constant)
{
  if(constant.empty() || !isdigit(static_cast<unsigned char>(constant[0])))
    return 0;
  return std::strtol(constant.c_str(), nullptr, 10);
}

configt::cppt::cpp_standardt
gcc_versiont::cpp_standard(const std::string &cplusplus)
{
  using cpp_standardt = configt::cppt::cpp_standardt;
  const long value = integer_constant(cplusplus);
  // A provisional mode reports a value between those of the previous standard
  // and of the next one (201500L for GCC 5's c++1z, 201709L for GCC 9's
  // c++2a, 202100L for GCC 11's c++2b, 202400L for GCC 14's c++26), which
  // selects the next one. Modes newer than C++26 select C++26.
  if(value > 202302L)
    return cpp_standardt::CPP26;
  else if(value > 202002L)
    return cpp_standardt::CPP23;
  else if(value > 201703L)
    return cpp_standardt::CPP20;
  else if(value > 201402L)
    return cpp_standardt::CPP17;
  else if(value > 201103L)
    return cpp_standardt::CPP14;
  else if(value > 199711L)
    return cpp_standardt::CPP11;
  else
    return cpp_standardt::CPP98;
}

void gcc_versiont::get(const std::string &executable)
{
  // Asking the compiler means running it once for the C macros and, for GCC
  // and Clang, again for the C++ macros. cbmc and goto-cc ask at start-up,
  // and the C++ front end asks again for each parser and each type checker
  // it constructs. Which compiler the search path finds does not change
  // while CBMC runs, so remember the answer for each executable and search
  // path.
  // Not thread-safe; no front end asks from more than one thread.
  static std::map<std::pair<std::string, std::string>, gcc_versiont> known;
  const char *search_path = std::getenv("PATH");
  std::pair<std::string, std::string> key{
    executable, search_path == nullptr ? "" : search_path};
  const auto known_it = known.find(key);
  if(known_it != known.end())
  {
    *this = known_it->second;
    return;
  }

  temporary_filet tmp_file_in("goto-gcc.", ".in");
  temporary_filet tmp_file_out("goto-gcc.", ".out");
  temporary_filet tmp_file_err("goto-gcc.", ".err");

  {
    std::ofstream out(tmp_file_in());

    out << "#if defined(__clang_major__)\n"
           "clang __clang_major__ __clang_minor__ __clang_patchlevel__\n"
           "#elif defined(__BCC__)\n"
           "bcc 0 0 0\n"
           "#else\n"
           "gcc __GNUC__ __GNUC_MINOR__ __GNUC_PATCHLEVEL__\n"
           "#endif\n"
           "default_c_standard __STDC_VERSION__\n";
  }

  // some variants output stuff on stderr, say Apple LLVM,
  // which we silence.
  int result = run(
    executable,
    {executable, "-E", "-", "-o", "-"},
    tmp_file_in(),
    tmp_file_out(),
    tmp_file_err());

  // Start from the defaults, so that the answer stored below does not depend
  // on what this object held before.
  *this = gcc_versiont{};

  if(result >= 0)
  {
    std::ifstream in(tmp_file_out());
    std::string line;

    while(!in.fail() && std::getline(in, line))
    {
      if(line.empty() || line[0] == '#')
        continue;

      auto split = split_string(line, ' ');

      if(split.size() >= 4)
      {
        if(split[0] == "gcc")
          flavor = flavort::GCC;
        else if(split[0] == "bcc")
          flavor = flavort::BCC;
        else if(split[0] == "clang")
          flavor = flavort::CLANG;

        v_major = unsafe_string2unsigned(split[1]);
        v_minor = unsafe_string2unsigned(split[2]);
        v_patchlevel = unsafe_string2unsigned(split[3]);
      }
      else if(split.size() == 2 && split[0] == "default_c_standard")
      {
        if(split[1] == "199901L")
          default_c_standard = configt::ansi_ct::c_standardt::C99;
        else if(split[1] == "201112L")
          default_c_standard = configt::ansi_ct::c_standardt::C11;
        else if(split[1] == "201710L")
          default_c_standard = configt::ansi_ct::c_standardt::C17;
        else if(split[1] == "202000L" || split[1] == "202311L")
          default_c_standard = configt::ansi_ct::c_standardt::C23;
      }
    }

    if(flavor == flavort::GCC || flavor == flavort::CLANG)
    {
      // Grab the default C++ standard. Unfortunately this requires another
      // run, as the compiler can't preprocess two files in one go.

      temporary_filet cpp_in("goto-gcc.", ".cpp");
      temporary_filet cpp_out("goto-gcc.", ".out");
      temporary_filet cpp_err("goto-gcc.", ".err");

      {
        std::ofstream out(cpp_in());
        out << "default_cxx_standard __cplusplus\n";
      }

      result = run(
        executable,
        {executable, "-E", "-x", "c++", "-", "-o", "-"},
        cpp_in(),
        cpp_out(),
        cpp_err());

      if(result >= 0)
      {
        std::ifstream in2(cpp_out());

        while(!in2.fail() && std::getline(in2, line))
        {
          if(line.empty() || line[0] == '#')
            continue;

          auto split = split_string(line, ' ');

          if(split.size() == 2 && split[0] == "default_cxx_standard")
            default_cxx_standard = cpp_standard(split[1]);
        }
      }
    }
  }

  known.emplace(std::move(key), *this);
}

bool gcc_versiont::is_at_least(
  unsigned _major,
  unsigned _minor,
  unsigned _patchlevel) const
{
  return v_major > _major || (v_major == _major && v_minor > _minor) ||
         (v_major == _major && v_minor == _minor &&
          v_patchlevel >= _patchlevel);
}

std::ostream &operator<<(std::ostream &out, const gcc_versiont &v)
{
  return out << v.v_major << '.' << v.v_minor << '.' << v.v_patchlevel;
}

void configure_gcc(const gcc_versiont &gcc_version)
{
  // ISO/IEC TS 18661-3:2015 support was introduced with gcc 7.0
  if(
    gcc_version.flavor == gcc_versiont::flavort::GCC &&
    gcc_version.is_at_least(7u))
  {
    config.ansi_c.ts_18661_3_Floatn_types = true;
  }

  const auto gcc_float128_minor_version =
    config.ansi_c.arch == "x86_64" ? 3u : 5u;

  // __float128 exists (as a typedef) since gcc 4.5 everywhere,
  // and since 4.3 on x86_64
  config.ansi_c.gcc__float128_type =
    gcc_version.flavor == gcc_versiont::flavort::GCC &&
    gcc_version.is_at_least(4u, gcc_float128_minor_version);
  config.ansi_c.__float128_is_keyword =
    gcc_version.flavor == gcc_versiont::flavort::CLANG ||
    (gcc_version.flavor == gcc_versiont::flavort::GCC &&
     config.ansi_c.arch == "arm64" &&
     config.ansi_c.os == configt::ansi_ct::ost::OS_MACOS &&
     config.ansi_c.gcc__float128_type);

  config.ansi_c.float16_type =
    (gcc_version.flavor == gcc_versiont::flavort::GCC &&
     gcc_version.is_at_least(12u)) ||
    (gcc_version.flavor == gcc_versiont::flavort::CLANG &&
     gcc_version.is_at_least(15u));

  config.ansi_c.bf16_type =
    (gcc_version.flavor == gcc_versiont::flavort::GCC &&
     gcc_version.is_at_least(13u)) ||
    (gcc_version.flavor == gcc_versiont::flavort::CLANG &&
     gcc_version.is_at_least(15u));

  config.ansi_c.fp16_type =
    (gcc_version.flavor == gcc_versiont::flavort::GCC &&
     gcc_version.is_at_least(4u, 5u) &&
     (config.ansi_c.arch == "arm" || config.ansi_c.arch == "arm64")) ||
    (gcc_version.flavor == gcc_versiont::flavort::CLANG &&
     gcc_version.is_at_least(6u));
}
