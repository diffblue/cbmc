/*******************************************************************\

Module:

Author:

\*******************************************************************/

#include "cpp_util.h"

#include <util/std_expr.h>
#include <util/symbol.h>

symbol_exprt cpp_symbol_expr(const symbolt &symbol)
{
  symbol_exprt tmp(symbol.name, symbol.type);

  if(symbol.is_lvalue)
    tmp.set(ID_C_lvalue, true);

  return tmp;
}

irep_idt leading_type_name_identifier(const irept &type)
{
  const irept *t = &type;
  while(t->id() != ID_cpp_name)
  {
    // descend into the first sub-tree that can contain the type name: a
    // merged_type lists cv-qualifiers (`const', leaves) before or after it
    const irept *next = nullptr;
    for(const auto &sub : t->get_sub())
    {
      if(sub.id() == ID_cpp_name || !sub.get_sub().empty())
      {
        next = &sub;
        break;
      }
    }
    if(next == nullptr)
      return irep_idt{};
    t = next;
  }
  if(t->get_sub().empty())
    return irep_idt{};
  return t->get_sub().front().get(ID_identifier);
}
