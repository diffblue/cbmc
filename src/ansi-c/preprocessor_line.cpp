/*******************************************************************\

Module: ANSI-C Language Conversion

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// ANSI-C Language Conversion

#include "preprocessor_line.h"

#include <util/line_marker.h>
#include <util/parser.h>

void preprocessor_line(const char *text, parsert &parser)
{
  const auto marker = parse_line_marker(text);
  if(!marker.has_value())
    return;

  parser.set_line_no(marker->line_number);
  if(marker->file_name.has_value())
    parser.set_file(*marker->file_name);
}
