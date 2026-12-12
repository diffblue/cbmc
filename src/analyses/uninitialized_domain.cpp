/*******************************************************************\

Module: Detection for Uninitialized Local Variables

Author: Daniel Kroening

Date: January 2010

\*******************************************************************/

/// \file
/// Detection for Uninitialized Local Variables

#include "uninitialized_domain.h"

#include <util/pointer_expr.h>
#include <util/std_expr.h>

#include <list>

void uninitialized_domaint::transform(
  const irep_idt &,
  trace_ptrt trace_from,
  const irep_idt &,
  trace_ptrt,
  ai_baset &,
  const namespacet &ns)
{
  locationt from{trace_from->current_location()};

  if(has_values.is_false())
    return;

  if(from->is_decl())
  {
    const irep_idt &identifier = from->decl_symbol().identifier();
    const symbolt &symbol = ns.lookup(identifier);

    if(!symbol.is_static_lifetime)
      uninitialized.insert(identifier);
  }
  else
  {
    std::list<exprt> read = expressions_read(*from);
    std::list<exprt> written = expressions_written(*from);

    for(const auto &expr : written)
      assign(expr);

    // we only care about the *first* uninitalized use
    for(const auto &expr : read)
      assign(expr);

    // a variable whose address is taken may be initialized through the
    // pointer, e.g., by a function that the address is passed to
    for(const auto &expr : read)
    {
      expr.visit_pre(
        [this](const exprt &e)
        {
          if(e.id() == ID_address_of)
            assign(to_address_of_expr(e).object());
        });
    }
  }
}

void uninitialized_domaint::assign(const exprt &lhs)
{
  if(lhs.id()==ID_index)
    assign(to_index_expr(lhs).array());
  else if(lhs.id()==ID_member)
    assign(to_member_expr(lhs).struct_op());
  else if(lhs.id()==ID_symbol)
    uninitialized.erase(to_symbol_expr(lhs).identifier());
}

void uninitialized_domaint::output(
  std::ostream &out,
  const ai_baset &,
  const namespacet &) const
{
  if(has_values.is_known())
    out << has_values.to_string() << '\n';
  else
  {
    for(const auto &id : uninitialized)
      out << id << '\n';
  }
}

/// \return returns true iff there is something new
bool uninitialized_domaint::merge(
  const uninitialized_domaint &other,
  trace_ptrt,
  trace_ptrt)
{
  auto old_uninitialized=uninitialized.size();

  uninitialized.insert(
    other.uninitialized.begin(),
    other.uninitialized.end());

  bool changed=
    (has_values.is_false() && !other.has_values.is_false()) ||
    old_uninitialized!=uninitialized.size();
  has_values=tvt::unknown();

  return changed;
}
