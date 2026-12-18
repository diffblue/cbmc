/*******************************************************************\

Module: Read Goto Programs

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Read Goto Programs

#ifndef CPROVER_GOTO_PROGRAMS_LINK_GOTO_MODEL_H
#define CPROVER_GOTO_PROGRAMS_LINK_GOTO_MODEL_H

#include <util/replace_symbol.h>

class goto_modelt;
class initializer_referencest;
class message_handlert;

/// Link goto model \p src into goto model \p dest, invalidating \p src in this
/// process. Linking may require updates to object types contained in \p dest,
/// which need to be applied using \ref finalize_linking.
/// \param dest: the goto model to link into
/// \param src: the goto model to link
/// \param message_handler: for diagnostics
/// \param initializer_references: if not null, an index of the values of
///   \p dest's symbol table, which makes linking several goto models into
///   \p dest one at a time take time linear in their number rather than
///   quadratic: pass the same object for each of these calls, and do not
///   change the values of \p dest's symbols in between (see
///   \ref initializer_referencest)
/// \return nullopt if linking fails, else a (possibly empty) collection of
///   replacements to be applied.
[[nodiscard]] std::optional<replace_symbolt::expr_mapt> link_goto_model(
  goto_modelt &dest,
  goto_modelt &&src,
  message_handlert &message_handler,
  initializer_referencest *initializer_references = nullptr);

/// Apply \p type_updates to \p dest, where \p type_updates were constructed
/// from one or more calls to \p link_goto_model.
void finalize_linking(
  goto_modelt &dest,
  const replace_symbolt::expr_mapt &type_updates);

#endif // CPROVER_GOTO_PROGRAMS_LINK_GOTO_MODEL_H
