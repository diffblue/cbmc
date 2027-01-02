/*******************************************************************\

Module: ANSI-C Misc Utilities

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// ANSI-C Misc Utilities

#include "c_misc.h"

#include <util/escape_string.h>

std::string MetaString(const std::string &in, bool escape_non_ascii)
{
  return escape_string(in, escape_non_ascii);
}
