/*******************************************************************\

Module: A special command line object for the gcc-like options

Author: CM Wintersteiger

Date: June 2006

\*******************************************************************/

/// \file
/// A special command line object for the gcc-like options

#ifndef CPROVER_GOTO_CC_MS_CL_CMDLINE_H
#define CPROVER_GOTO_CC_MS_CL_CMDLINE_H

#include "goto_cc_cmdline.h"

#include <cstddef>

class ms_cl_cmdlinet:public goto_cc_cmdlinet
{
public:
  using cmdlinet::parse;
  virtual bool parse(int, const char **);

  ms_cl_cmdlinet()
  {
  }

  void parse_env();

  /// Warning level of /Wall
  static constexpr std::size_t all_warnings = 5;

  /// \return The warning level that the last of the options /w (level 0),
  ///   /W0 to /W4 and /Wall (\ref all_warnings) sets, or level 1, which is
  ///   cl's default
  std::size_t warning_level() const
  {
    return last_warning_level;
  }

protected:
  void process_non_cl_option(const std::string &s);
  void process_cl_option(const std::string &s);
  void process_response_file(const std::string &file);
  void process_response_file_line(const std::string &line);
  bool parse(const std::vector<std::string> &);

  /// \return The index in `options` of the option \p name, which is
  ///   added if it is not there yet: a short option if \p name has one
  ///   character, a long one otherwise
  std::size_t get_or_add_option(const std::string &name);

  /// See \ref warning_level
  std::size_t last_warning_level = 1;
};

#endif // CPROVER_GOTO_CC_MS_CL_CMDLINE_H
