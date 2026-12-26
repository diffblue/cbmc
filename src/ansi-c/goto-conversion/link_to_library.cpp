/*******************************************************************\

Module: Library Linking

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Library Linking

#include "link_to_library.h"

#include <util/json.h>
#include <util/message.h>
#include <util/structured_data.h>
#include <util/xml.h>

#include <goto-programs/compute_called_functions.h>
#include <goto-programs/goto_model.h>
#include <goto-programs/initialize_function.h>
#include <goto-programs/link_goto_model.h>

#include <linking/static_lifetime_init.h>

#include "goto_convert_functions.h"

#include <vector>

namespace
{
/// Keeps the messages sent to it, to pass them on to another handler, in
/// the order received, or to drop them.
class buffered_message_handlert : public message_handlert
{
public:
  explicit buffered_message_handlert(message_handlert &_target)
    : target(_target)
  {
    verbosity = target.get_verbosity();
  }

  void print(unsigned level, const std::string &message) override
  {
    message_handlert::print(level, message);
    messages.emplace_back([level, message](message_handlert &handler)
                          { handler.print(level, message); });
  }

  void print(unsigned level, const xmlt &xml) override
  {
    messages.emplace_back([level, xml](message_handlert &handler)
                          { handler.print(level, xml); });
  }

  void print(unsigned level, const jsont &json) override
  {
    messages.emplace_back([level, json](message_handlert &handler)
                          { handler.print(level, json); });
  }

  void print(unsigned level, const structured_datat &data) override
  {
    messages.emplace_back([level, data](message_handlert &handler)
                          { handler.print(level, data); });
  }

  void print(
    unsigned level,
    const std::string &message,
    const source_locationt &location) override
  {
    message_handlert::print(level, message);
    messages.emplace_back([level, message, location](message_handlert &handler)
                          { handler.print(level, message, location); });
  }

  void flush(unsigned level) override
  {
    messages.emplace_back([level](message_handlert &handler)
                          { handler.flush(level); });
  }

  std::string command(unsigned command) const override
  {
    return target.command(command);
  }

  /// Pass the messages kept so far on to the target handler.
  void pass_on()
  {
    for(const auto &message : messages)
      message(target);
    messages.clear();
  }

private:
  message_handlert &target;
  std::vector<std::function<void(message_handlert &)>> messages;
};
} // namespace

/// Whether \p library_model, about to be linked into \p goto_model, has
/// objects of static lifetime that \p goto_model does not have, which the
/// initialization function of \p goto_model, if it has one, then needs to
/// initialize.
static bool needs_initialization(
  const goto_modelt &goto_model,
  const goto_modelt &library_model)
{
  if(
    goto_model.goto_functions.function_map.find(INITIALIZE_FUNCTION) ==
    goto_model.goto_functions.function_map.end())
  {
    return false;
  }

  for(const auto &entry : library_model.symbol_table)
  {
    if(
      entry.second.is_static_lifetime && !entry.second.is_type &&
      !entry.second.is_macro && entry.second.type.id() != ID_code &&
      !goto_model.symbol_table.has_symbol(entry.first))
    {
      return true;
    }
  }

  return false;
}

/// Try to add \p missing_function from \p library to \p goto_model.
static std::pair<std::optional<replace_symbolt::expr_mapt>, bool>
add_one_function(
  goto_modelt &goto_model,
  message_handlert &message_handler,
  const std::function<void(
    const std::set<irep_idt> &,
    const symbol_tablet &,
    symbol_tablet &,
    message_handlert &)> &library,
  const irep_idt &missing_function)
{
  goto_modelt library_model;
  library(
    {missing_function},
    goto_model.symbol_table,
    library_model.symbol_table,
    message_handler);

  // convert to CFG
  if(
    library_model.symbol_table.symbols.find(missing_function) !=
      library_model.symbol_table.symbols.end() &&
    library_model.symbol_table.lookup_ref(missing_function).value.is_not_nil())
  {
    goto_convert(
      missing_function,
      library_model.symbol_table,
      library_model.goto_functions,
      message_handler);
    // this function is now included in goto_functions, no need to re-convert
    // should the goto binary be reloaded
    library_model.symbol_table.get_writeable_ref(missing_function)
      .set_compiled();
  }
  // We might need a function that's outside our own library, but brought in via
  // some header file included by the library. Those functions already exist in
  // goto_model.symbol_table, but haven't been converted just yet.
  else if(
    goto_model.symbol_table.symbols.find(missing_function) !=
      goto_model.symbol_table.symbols.end() &&
    goto_model.symbol_table.lookup_ref(missing_function).value.is_not_nil() &&
    !goto_model.symbol_table.lookup_ref(missing_function).is_compiled())
  {
    goto_convert(
      missing_function,
      goto_model.symbol_table,
      library_model.goto_functions,
      message_handler);
    // this function is now included in goto_functions, no need to re-convert
    // should the goto binary be reloaded
    goto_model.symbol_table.get_writeable_ref(missing_function).set_compiled();
  }

  // check whether additional initialization may be required
  const bool init_required = needs_initialization(goto_model, library_model);

  return {
    link_goto_model(goto_model, std::move(library_model), message_handler),
    init_required};
}

/// Try to add those of \p missing_functions that \p library has a model of
/// to \p goto_model with one call of \p library and one linking step,
/// rather than one of each per function, which (in add_one_function) takes
/// a run of the preprocessor and a pass over the whole program each.
/// \param goto_model: the goto model to add the functions to
/// \param message_handler: for the messages of library and linking
/// \param library: as for link_to_library
/// \param missing_functions: the functions to add
/// \param [out] added: the functions added, if any
/// \return Nothing if this is not done, in which case \p goto_model is
///   unchanged and no message has been output: when \p library has a model
///   of fewer than two of the functions, when \p library reports an error
///   or a warning, or when linking reports an error (adding them one at a
///   time then reports which function failed). Otherwise the type updates
///   that linking made and whether the initialization function needs to be
///   recreated, as from add_one_function.
static std::optional<std::pair<replace_symbolt::expr_mapt, bool>>
add_functions_at_once(
  goto_modelt &goto_model,
  message_handlert &message_handler,
  const std::function<void(
    const std::set<irep_idt> &,
    const symbol_tablet &,
    symbol_tablet &,
    message_handlert &)> &library,
  const std::vector<irep_idt> &missing_functions,
  std::vector<irep_idt> &added)
{
  if(missing_functions.size() < 2)
    return {};

  buffered_message_handlert buffer{message_handler};
  goto_modelt library_model;
  library(
    std::set<irep_idt>{missing_functions.begin(), missing_functions.end()},
    goto_model.symbol_table,
    library_model.symbol_table,
    buffer);
  // Models type checked together may conflict where they did not on their
  // own (the C++ library's models of new and delete each initialize
  // __CPROVER_new_object, which in one translation unit gives a warning).
  if(
    buffer.get_message_count(messaget::M_ERROR) != 0 ||
    buffer.get_message_count(messaget::M_WARNING) != 0)
  {
    return {};
  }

  std::vector<irep_idt> modelled;
  for(const irep_idt &id : missing_functions)
  {
    const symbolt *symbol = library_model.symbol_table.lookup(id);
    if(symbol != nullptr && symbol->value.is_not_nil())
      modelled.push_back(id);
  }
  if(modelled.size() < 2)
    return {};

  for(const irep_idt &id : modelled)
  {
    goto_convert(
      id, library_model.symbol_table, library_model.goto_functions, buffer);
    // this function is now included in goto_functions, no need to re-convert
    // should the goto binary be reloaded
    library_model.symbol_table.get_writeable_ref(id).set_compiled();
  }
  if(buffer.get_message_count(messaget::M_ERROR) != 0)
    return {};

  // check whether additional initialization may be required
  const bool init_required = needs_initialization(goto_model, library_model);

  // linking changes the symbol table before it reports an error, and the
  // goto functions only after linking the symbol tables succeeded
  symbol_tablet symbol_table_before = goto_model.symbol_table;
  auto updates = link_goto_model(goto_model, std::move(library_model), buffer);
  if(!updates.has_value() || buffer.get_message_count(messaget::M_ERROR) != 0)
  {
    goto_model.symbol_table.swap(symbol_table_before);
    return {};
  }

  buffer.pass_on();
  added = std::move(modelled);
  return {{std::move(*updates), init_required}};
}

/// Complete missing function definitions using the \p library.
/// \param goto_model: goto model that may contain function calls and symbols
///   with missing function bodies
/// \param message_handler: message handler to report library processing
///   problems
/// \param library: generator function that produces function definitions (in
///   the symbol table that is the third parameter) for a given set of symbol
///   names (first parameter) that have no body in the source symbol table
///   (second parameter).
void link_to_library(
  goto_modelt &goto_model,
  message_handlert &message_handler,
  const std::function<void(
    const std::set<irep_idt> &,
    const symbol_tablet &,
    symbol_tablet &,
    message_handlert &)> &library)
{
  // this needs a fixedpoint, as library functions
  // may depend on other library functions

  std::set<irep_idt> added_functions;
  // Linking in library functions (now seeing full definitions rather than
  // forward declarations, or perhaps even cases of missing forward
  // declarations) may result in type changes to objects.
  replace_symbolt::expr_mapt object_type_updates;
  bool need_reinit = false;

  while(true)
  {
    std::unordered_set<irep_idt> called_functions =
      compute_called_functions(goto_model.goto_functions);

    // the functions to add in this round, all at once if possible
    std::vector<irep_idt> missing_functions;
    for(const auto &id : called_functions)
    {
      goto_functionst::function_mapt::const_iterator f_it =
        goto_model.goto_functions.function_map.find(id);
      if(
        (f_it == goto_model.goto_functions.function_map.end() ||
         !f_it->second.body_available()) &&
        added_functions.find(id) == added_functions.end())
      {
        missing_functions.push_back(id);
      }
    }
    std::vector<irep_idt> added_at_once;
    if(
      auto at_once_result = add_functions_at_once(
        goto_model, message_handler, library, missing_functions, added_at_once))
    {
      added_functions.insert(added_at_once.begin(), added_at_once.end());
      need_reinit |= at_once_result->second;
      object_type_updates.insert(
        at_once_result->first.begin(), at_once_result->first.end());
    }

    bool changed = !added_at_once.empty();
    for(const auto &id : called_functions)
    {
      goto_functionst::function_mapt::const_iterator f_it =
        goto_model.goto_functions.function_map.find(id);

      if(
        f_it != goto_model.goto_functions.function_map.end() &&
        f_it->second.body_available())
      {
        // it's overridden!
      }
      else if(added_functions.find(id) != added_functions.end())
      {
        // already added
      }
      else
      {
        changed = true;
        added_functions.insert(id);

        auto one_result =
          add_one_function(goto_model, message_handler, library, id);
        auto updates_opt = one_result.first;
        need_reinit |= one_result.second;
        if(!updates_opt.has_value())
        {
          messaget log{message_handler};
          log.warning() << "Linking library function '" << id << "' failed"
                        << messaget::eom;
          continue;
        }
        object_type_updates.insert(updates_opt->begin(), updates_opt->end());
      }
    }

    // done?
    if(!changed)
      break;
  }

  if(need_reinit && goto_model.can_produce_function(INITIALIZE_FUNCTION))
    recreate_initialize_function(goto_model, message_handler);

  if(!object_type_updates.empty())
    finalize_linking(goto_model, object_type_updates);
}
