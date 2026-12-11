/*******************************************************************\

Module: gcc version numbering scheme

Author: Daniel Kroening

Date: May 2018

\*******************************************************************/

#ifndef CPROVER_GOTO_CC_GCC_VERSION_H
#define CPROVER_GOTO_CC_GCC_VERSION_H

#include <iosfwd>
#include <string>

#include <util/config.h>

class gcc_versiont
{
public:
  unsigned v_major, v_minor, v_patchlevel;

  /// Set the members to the version of the compiler \p executable, which
  /// is run (as the search path finds it) the first time this process asks
  /// for it with this search path; later calls give the same answer
  /// without running it again. Members that the compiler's output does not
  /// determine get the values of a default-constructed object.
  void get(const std::string &executable);

  bool is_at_least(
    unsigned v_major,
    unsigned v_minor = 0,
    unsigned v_patchlevel = 0) const;

  enum class flavort
  {
    UNKNOWN,
    CLANG,
    GCC,
    BCC
  } flavor;

  configt::ansi_ct::c_standardt default_c_standard;
  configt::cppt::cpp_standardt default_cxx_standard;

  /// \return the C++ standard whose value of `__cplusplus` is \p cplusplus,
  ///   such as 201703L; C++98 when \p cplusplus is no integer constant
  static configt::cppt::cpp_standardt
  cpp_standard(const std::string &cplusplus);

  gcc_versiont()
    : v_major(0),
      v_minor(0),
      v_patchlevel(0),
      flavor(flavort::UNKNOWN),
      default_c_standard(configt::ansi_ct::c_standardt::C89),
      default_cxx_standard(configt::cppt::cpp_standardt::CPP98)
  {
  }
};

void configure_gcc(const gcc_versiont &);

std::ostream &operator<<(std::ostream &, const gcc_versiont &);

#endif
