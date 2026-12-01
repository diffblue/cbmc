/*******************************************************************\

Module: C++ Language Type Checking

Author: Daniel Kroening, kroening@cs.cmu.edu

\*******************************************************************/

/// \file
/// C++ Language Type Checking

#include "cpp_typecheck.h"

void cpp_typecheckt::convert(cpp_linkage_spect &linkage_spec)
{
  irep_idt old_linkage_spec = current_linkage_spec;

  current_linkage_spec = linkage_spec.linkage().get(ID_value);

  // there is a linkage spec "C++", which we know as "cpp"
  if(current_linkage_spec == "C++")
    current_linkage_spec = ID_cpp;

  // do the declarations
  for(auto it = linkage_spec.items().begin(); it != linkage_spec.items().end();
      it++)
  {
    const std::size_t errors_before =
      get_message_handler().get_message_count(messaget::M_ERROR);
    try
    {
      convert(*it);
    }
    catch(int)
    {
      // N5008 [dcl.link]/5: a linkage-specification does not establish a
      // scope; its declarations are those of the enclosing namespace.  As
      // for those (typecheck), the later ones are still converted, and a
      // failed one fails the translation unit.  The error count used to be
      // reset here, which let a program whose declarations in an
      // `extern "C"' block did not type-check be verified without them.
      report_failed_item(*it, errors_before);
    }
  }

  // back to previous linkage spec
  current_linkage_spec = old_linkage_spec;
}
