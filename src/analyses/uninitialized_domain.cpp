/*******************************************************************\

Module: Detection for Uninitialized Local Variables

Author: Daniel Kroening

Date: January 2010

\*******************************************************************/

/// \file
/// Detection for Uninitialized Local Variables

#include "uninitialized_domain.h"

#include <util/pointer_expr.h>
#include <util/prefix.h>
#include <util/std_expr.h>
#include <util/std_types.h>
#include <util/symbol.h>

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
    {
      for(const auto &cell : uninitialized_cells(symbol, ns))
        uninitialized.insert(cell);
    }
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

std::vector<irep_idt>
uninitialized_cells(const symbolt &symbol, const namespacet &ns)
{
  const typet &type = symbol.type.id() == ID_struct_tag
                        ? ns.follow_tag(to_struct_tag_type(symbol.type))
                        : symbol.type;

  std::vector<irep_idt> result;

  if(type.id() == ID_struct)
  {
    for(const auto &component : to_struct_type(type).components())
    {
      if(!component.get_is_padding())
      {
        result.push_back(
          id2string(symbol.name) + "." + id2string(component.get_name()));
      }
    }
  }

  if(result.empty())
    result.push_back(symbol.name);

  return result;
}

std::optional<std::pair<irep_idt, irep_idt>>
uninitialized_access(const exprt &expr)
{
  const exprt *e = &expr;
  irep_idt component;

  while(true)
  {
    if(e->id() == ID_member)
    {
      component = to_member_expr(*e).get_component_name();
      e = &to_member_expr(*e).struct_op();
    }
    else if(e->id() == ID_index)
    {
      // an element of an array component is part of the component; an
      // element of an array variable is part of the variable
      component = irep_idt();
      e = &to_index_expr(*e).array();
    }
    else if(e->id() == ID_symbol)
      return std::make_pair(to_symbol_expr(*e).identifier(), component);
    else
      return {};
  }
}

void uninitialized_domaint::assign(const exprt &lhs)
{
  const auto access = uninitialized_access(lhs);
  if(!access.has_value())
    return;

  const std::string &identifier = id2string(access->first);

  if(!access->second.empty())
  {
    // a component of a struct variable, or of a variable of another type
    // (such as a union) that is tracked as a whole
    uninitialized.erase(identifier + "." + id2string(access->second));
    uninitialized.erase(access->first);
  }
  else
  {
    // the whole variable, and all of its components
    uninitialized.erase(access->first);
    // irep_idt is not ordered lexicographically: search the whole set
    const std::string prefix = identifier + ".";
    for(auto it = uninitialized.begin(); it != uninitialized.end();)
    {
      if(has_prefix(id2string(*it), prefix))
        it = uninitialized.erase(it);
      else
        ++it;
    }
  }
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
