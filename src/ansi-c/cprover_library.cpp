/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "cprover_library.h"

#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/symbol_table_base.h>

#include "ansi_c_language.h"

#include <sstream>

// cprover_library.inc may not have been generated when running Doxygen, thus
// make Doxygen skip this part
/// \cond
static const struct cprover_library_entryt cprover_library[] =
#include "cprover_library.inc" // IWYU pragma: keep
  ;                            // NOLINT(whitespace/semicolon)
/// \endcond

static std::string get_cprover_library_text(
  const std::set<irep_idt> &functions,
  const symbol_table_baset &symbol_table,
  const bool force_load)
{
  std::ostringstream library_text;

  library_text << "#line 1 \"<built-in-additions>\"\n"
                  "#define " CPROVER_PREFIX "malloc_failure_mode "
               << std::to_string(config.ansi_c.malloc_failure_mode)
               << "\n"
                  "#define " CPROVER_PREFIX "malloc_failure_mode_return_null "
               << std::to_string(config.ansi_c.malloc_failure_mode_return_null)
               << "\n"
                  "#define " CPROVER_PREFIX
                  "malloc_failure_mode_assert_then_assume "
               << std::to_string(
                    config.ansi_c.malloc_failure_mode_assert_then_assume)
               << "\n"
                  "#define " CPROVER_PREFIX "malloc_may_fail "
               << std::to_string(config.ansi_c.malloc_may_fail) << "\n";

  library_text <<
    "#line 1 \"<builtin-library>\"\n"
    "#undef inline\n";

  if(config.ansi_c.string_abstraction)
    library_text << "#define " CPROVER_PREFIX "STRING_ABSTRACTION\n";

  if(config.ansi_c.dfcc_debug_lib)
    library_text << "#define " CPROVER_PREFIX "DFCC_DEBUG_LIB\n";

  if(config.ansi_c.simple_invalid_pointer_model)
    library_text << "#define " CPROVER_PREFIX
                    "DFCC_SIMPLE_INVALID_POINTER_MODEL\n";

  return get_cprover_library_text(
    functions, symbol_table, cprover_library, library_text.str(), force_load);
}

std::string get_cprover_library_text(
  const std::set<irep_idt> &functions,
  const symbol_table_baset &symbol_table,
  const struct cprover_library_entryt cprover_library[],
  const std::string &prologue,
  const bool force_load)
{
  // the default mode is ios_base::out which means subsequent write to the
  // stream will overwrite the original content
  std::ostringstream library_text(prologue, std::ios_base::ate);

  std::size_t count=0;

  for(const cprover_library_entryt *e = cprover_library; e->function != nullptr;
      e++)
  {
    irep_idt id=e->function;

    if(functions.find(id)!=functions.end())
    {
      symbol_table_baset::symbolst::const_iterator old =
        symbol_table.symbols.find(id);

      if(
        force_load ||
        (old != symbol_table.symbols.end() && old->second.value.is_nil()))
      {
        count++;
        library_text << e->model << '\n';
      }
    }
  }

  if(count==0)
    return std::string();
  else
    return library_text.str();
}

/// Whether the model of \p function may change what the models after it in
/// the same translation unit mean: it defines or undefines a macro other
/// than the guard `__CPROVER_..._INCLUDED` of a header it includes (such as
/// `\#undef isnan` before defining isnan, which would make a later model's
/// `isnan(x)` call that function rather than expand the type-generic macro),
/// or it does not pop each `\#pragma CPROVER check` state it pushes.
static bool model_changes_preprocessor_state(const irep_idt &function)
{
  const cprover_library_entryt *entry = nullptr;
  for(const cprover_library_entryt *e = cprover_library; e->function != nullptr;
      e++)
  {
    if(function == e->function)
    {
      entry = e;
      break;
    }
  }
  if(entry == nullptr)
    return false;

  const std::string guard_prefix = CPROVER_PREFIX;
  const std::string guard_suffix = "_INCLUDED";
  std::istringstream in{entry->model};
  std::string line;
  long pushed = 0;
  while(std::getline(in, line))
  {
    std::size_t i = line.find_first_not_of(" \t");
    if(i == std::string::npos || line[i] != '#')
      continue;
    i = line.find_first_not_of(" \t", i + 1);
    if(i == std::string::npos)
      continue;
    if(line.compare(i, 5, "undef") == 0)
      return true;
    if(line.compare(i, 6, "define") == 0)
    {
      const std::size_t begin = line.find_first_not_of(" \t", i + 6);
      if(begin == std::string::npos)
        return true;
      const std::size_t end = line.find_first_of(" \t(", begin);
      const std::string macro = line.substr(begin, end - begin);
      const bool guard =
        macro.size() > guard_prefix.size() + guard_suffix.size() &&
        macro.compare(0, guard_prefix.size(), guard_prefix) == 0 &&
        macro.compare(
          macro.size() - guard_suffix.size(),
          guard_suffix.size(),
          guard_suffix) == 0 &&
        line.find_first_not_of(
          " \t", end == std::string::npos ? line.size() : end) ==
          std::string::npos;
      if(!guard)
        return true;
    }
    else if(line.compare(i, 6, "pragma") == 0)
    {
      if(line.find("CPROVER check push") != std::string::npos)
        ++pushed;
      else if(line.find("CPROVER check pop") != std::string::npos)
        --pushed;
    }
  }
  return pushed != 0;
}

void cprover_c_library_factory(
  const std::set<irep_idt> &functions,
  const symbol_table_baset &symbol_table,
  symbol_table_baset &dest_symbol_table,
  message_handlert &message_handler)
{
  if(config.ansi_c.lib==configt::ansi_ct::libt::LIB_NONE)
    return;

  // The models of several functions share one translation unit, which is
  // preprocessed, parsed and type checked once: link_to_library asks for all
  // the functions that one round of linking needs. A model that may change
  // what the models after it mean gets a translation unit of its own, as
  // each model had when link_to_library asked for one function at a time.
  std::set<irep_idt> remaining = functions;
  std::set<irep_idt> on_their_own;
  if(remaining.size() > 1)
  {
    for(auto it = remaining.begin(); it != remaining.end();)
    {
      if(model_changes_preprocessor_state(*it))
      {
        on_their_own.insert(*it);
        it = remaining.erase(it);
      }
      else
        ++it;
    }
  }

  std::string library_text =
    get_cprover_library_text(remaining, symbol_table, false);

  add_library(library_text, dest_symbol_table, message_handler);

  for(const irep_idt &function : on_their_own)
  {
    add_library(
      get_cprover_library_text({function}, symbol_table, false),
      dest_symbol_table,
      message_handler);
  }
}

void add_library(
  const std::string &src,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler,
  const std::set<irep_idt> &keep)
{
  if(src.empty())
    return;

  std::istringstream in(src);

  ansi_c_languaget ansi_c_language;
  ansi_c_language.parse(in, "", message_handler);

  ansi_c_language.typecheck(
    symbol_table, "<built-in-library>", message_handler, true, keep);
}

void cprover_c_library_factory_force_load(
  const std::set<irep_idt> &functions,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler)
{
  std::string library_text =
    get_cprover_library_text(functions, symbol_table, true);
  add_library(library_text, symbol_table, message_handler, functions);
}
