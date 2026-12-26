/*******************************************************************\

Module: ANSI-C Linking

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Index of the symbols that the initializers of a symbol table refer to

#include "initializer_references.h"

#include <util/symbol_table_base.h>

/// Add the identifiers of all symbol expressions in \p irep, including those
/// in types and comments (which replace_symbolt also looks into), to \p dest.
static void
find_symbol_identifiers(const irept &irep, std::unordered_set<irep_idt> &dest)
{
  std::vector<const irept *> stack{&irep};
  while(!stack.empty())
  {
    const irept &current = *stack.back();
    stack.pop_back();

    if(current.id() == ID_symbol)
    {
      const irep_idt &identifier = current.get(ID_identifier);
      if(!identifier.empty())
        dest.insert(identifier);
    }

    for(const auto &sub : current.get_sub())
      stack.push_back(&sub);

    for(const auto &named_sub : current.get_named_sub())
    {
      // source locations do not refer to symbols
      if(named_sub.first != ID_C_source_location)
        stack.push_back(&named_sub.second);
    }
  }
}

bool initializer_referencest::is_initializer(const symbolt &symbol)
{
  return !symbol.is_type && !symbol.is_macro && symbol.value.is_not_nil();
}

void initializer_referencest::build(const symbol_table_baset &symbol_table)
{
  built = true;
  for(const auto &symbol_pair : symbol_table.symbols)
    record(symbol_pair.second);
}

void initializer_referencest::record(const symbolt &symbol)
{
  if(!is_initializer(symbol))
    return;

  auto entry = recorded_values.emplace(symbol.name, symbol.value);
  if(!entry.second)
  {
    // a value that is not shared with the recorded copy has changed since
    if(&entry.first->second.read() == &symbol.value.read())
      return;
    entry.first->second = symbol.value;
  }

  std::unordered_set<irep_idt> identifiers;
  find_symbol_identifiers(symbol.value, identifiers);
  for(const auto &identifier : identifiers)
    referrers[identifier].push_back(symbol.name);
}

void initializer_referencest::rename(
  const irep_idt &old_identifier,
  const irep_idt &new_identifier)
{
  const auto entry = referrers.find(old_identifier);
  if(entry == referrers.end())
    return;

  // copy, as inserting may invalidate entry
  const std::vector<irep_idt> old_referrers = entry->second;
  auto &new_referrers = referrers[new_identifier];
  new_referrers.insert(
    new_referrers.end(), old_referrers.begin(), old_referrers.end());
}

void initializer_referencest::referring_symbols(
  const irep_idt &identifier,
  std::unordered_set<irep_idt> &dest) const
{
  const auto entry = referrers.find(identifier);
  if(entry != referrers.end())
    dest.insert(entry->second.begin(), entry->second.end());
}
