/*******************************************************************\

Module: Diagnostics of C Preprocessors

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Diagnostics of C Preprocessors

#include "preprocessor_diagnostics.h"

#include "message.h"
#include "prefix.h"
#include "source_location.h"

#include <cctype>
#include <istream>

static void
error_parse_line(const std::string &line, bool warning_only, messaget &message)
{
  std::string error_msg = line;
  source_locationt saved_error_location;

  if(has_prefix(line, "file "))
  {
    const char *tptr = line.c_str();
    int state = 0;
    std::string file, line_no, column, _error_msg, function;

    tptr += 5;

    char previous = 0;

    while(*tptr != 0)
    {
      if(has_prefix(tptr, " line ") && state != 4)
      {
        state = 1;
        tptr += 6;
        continue;
      }
      else if(has_prefix(tptr, " column ") && state != 4)
      {
        state = 2;
        tptr += 8;
        continue;
      }
      else if(has_prefix(tptr, " function ") && state != 4)
      {
        state = 3;
        tptr += 10;
        continue;
      }
      else if(*tptr == ':' && state != 4)
      {
        if(tptr[1] == ' ' && previous != ':')
        {
          state = 4;
          tptr++;
          while(*tptr == ' ')
            tptr++;
          continue;
        }
      }

      if(state == 0) // file
        file += *tptr;
      else if(state == 1) // line number
        line_no += *tptr;
      else if(state == 2) // column
        column += *tptr;
      else if(state == 3) // function
        function += *tptr;
      else if(state == 4) // error message
        _error_msg += *tptr;

      previous = *tptr;

      tptr++;
    }

    if(state == 4)
    {
      saved_error_location.set_file(file);
      saved_error_location.set_function(function);
      saved_error_location.set_line(line_no);
      saved_error_location.set_column(column);
      error_msg = _error_msg;
    }
  }
  else if(has_prefix(line, "In file included from "))
  {
  }
  else
  {
    const char *tptr = line.c_str();
    int state = 0;
    std::string file, line_no;

    while(*tptr != 0)
    {
      if(state == 0)
      {
        if(*tptr == ':')
          state++;
        else
          file += *tptr;
      }
      else if(state == 1)
      {
        if(*tptr == ':')
          state++;
        else if(isdigit(*tptr))
          line_no += *tptr;
        else
          state = 3;
      }

      tptr++;
    }

    if(state == 2)
    {
      saved_error_location.set_file(file);
      saved_error_location.clear_function();
      saved_error_location.set_line(line_no);
      saved_error_location.set_column(irep_idt());
    }
  }

  messaget::mstreamt &m = warning_only ? message.warning() : message.error();
  m.source_location = saved_error_location;
  m << error_msg << messaget::eom;
}

void report_preprocessor_diagnostics(
  std::istream &errors,
  bool warning_only,
  messaget &message)
{
  std::string line;

  while(std::getline(errors, line))
    error_parse_line(line, warning_only, message);
}
