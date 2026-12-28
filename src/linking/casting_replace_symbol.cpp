/*******************************************************************\

Module: ANSI-C Linking

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// ANSI-C Linking

#include "casting_replace_symbol.h"

#include <util/c_types.h>
#include <util/expr_initializer.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>

#include <goto-programs/goto_instruction_code.h>

#include "layout_compatibility.h"

/// Convert \p src, which has the type a callee uses, to \p type, the type the
/// caller declared, or the other way round.
exprt casting_replace_symbolt::convert_value(exprt src, const typet &type) const
{
  // a scalar return value is converted by its value, as it always was; only
  // aggregates are converted by their layout
  const auto is_aggregate = [](const typet &t)
  {
    return t.id() == ID_struct || t.id() == ID_union || t.id() == ID_array ||
           t.id() == ID_struct_tag || t.id() == ID_union_tag;
  };
  if(
    (is_aggregate(src.type()) || is_aggregate(type)) &&
    layout_compatibility(src.type(), type, ns) !=
      layout_compatibilityt::INCOMPATIBLE)
  {
    return layout_convert(src, type, ns);
  }
  return typecast_exprt::conditional_cast(src, type);
}

void casting_replace_symbolt::convert_arguments(
  exprt::operandst &arguments,
  const code_typet &callee_type) const
{
  const code_typet::parameterst &parameters = callee_type.parameters();
  for(std::size_t i = 0; i < arguments.size() && i < parameters.size(); ++i)
  {
    const typet &parameter_type = parameters[i].type();
    if(
      arguments[i].type() != parameter_type &&
      layout_compatibility(arguments[i].type(), parameter_type, ns) !=
        layout_compatibilityt::INCOMPATIBLE)
    {
      arguments[i] = layout_convert(arguments[i], parameter_type, ns);
    }
  }
}

/// Whether a type is a struct or union, or a tag of one.
static bool is_aggregate(const typet &type)
{
  return type.id() == ID_struct || type.id() == ID_union ||
         type.id() == ID_struct_tag || type.id() == ID_union_tag;
}

bool casting_replace_symbolt::replace(exprt &dest) const
{
  bool result = true; // unchanged

  // first look at type

  const exprt &const_dest(dest);
  if(have_to_replace(const_dest.type()))
    if(!replace_symbolt::replace(dest.type()))
      result = false;

  // now do expression itself

  if(!have_to_replace(dest))
    return result;

  if(dest.id() == ID_side_effect)
  {
    if(auto call = expr_try_dynamic_cast<side_effect_expr_function_callt>(dest))
    {
      if(!have_to_replace(call->function()))
        return replace_symbolt::replace(dest);

      const typet use_type = call->function().type();

      result &= replace(call->function());
      for(auto &arg : call->arguments())
        result &= replace(arg);

      if(call->function().type() == use_type)
        return result;

      const code_typet &callee_type = to_code_type(call->function().type());
      convert_arguments(call->arguments(), callee_type);
      const typet &use_return_type = to_code_type(use_type).return_type();
      if(callee_type.return_type() == use_return_type)
        return false;

      call->type() = callee_type.return_type();
      if(use_return_type.id() == ID_empty)
      {
        // the value is not used
        dest = typecast_exprt{*call, use_return_type};
      }
      else if(
        callee_type.return_type().id() == ID_empty &&
        layout_compatibility(callee_type.return_type(), use_return_type, ns) !=
          layout_compatibilityt::INCOMPATIBLE)
      {
        // the caller expects a zero-sized value: make the call, then use
        // that value
        auto zero =
          zero_initializer(use_return_type, call->source_location(), ns);
        CHECK_RETURN(zero.has_value());
        dest = binary_exprt{*call, ID_comma, std::move(*zero), use_return_type};
      }
      else
        dest = convert_value(*call, use_return_type);

      return false;
    }
  }
  else if(
    dest.id() == ID_code && to_code(dest).get_statement() == ID_function_call)
  {
    // function bodies that are still code, e.g., in goto binaries that Kani
    // writes, which goto-cc converts after linking
    code_function_callt &call = to_code_function_call(to_code(dest));
    if(!have_to_replace(call.function()))
      return replace_symbolt::replace(dest);

    const typet use_type = call.function().type();

    result &= replace(call.function());
    for(auto &arg : call.arguments())
      result &= replace(arg);
    if(call.lhs().is_not_nil())
      result &= replace(call.lhs());

    if(call.function().type() == use_type)
      return result;

    const code_typet &callee_type = to_code_type(call.function().type());
    convert_arguments(call.arguments(), callee_type);

    const typet &return_type = callee_type.return_type();
    if(
      call.lhs().is_nil() || call.lhs().type() == return_type ||
      layout_compatibility(return_type, call.lhs().type(), ns) ==
        layout_compatibilityt::INCOMPATIBLE)
    {
      return false;
    }

    const exprt lhs = call.lhs();
    const source_locationt source_location = call.source_location();
    if(return_type.id() == ID_empty)
    {
      // the calling module declared a zero-sized return type
      call.lhs().make_nil();
      auto zero = zero_initializer(lhs.type(), source_location, ns);
      if(zero.has_value())
      {
        code_blockt block{{call, code_assignt{lhs, *zero, source_location}}};
        block.add_source_location() = source_location;
        dest = std::move(block);
      }
      return false;
    }

    side_effect_expr_function_callt value{
      call.function(), call.arguments(), return_type, source_location};
    code_assignt assignment{
      lhs, convert_value(std::move(value), lhs.type()), source_location};
    dest = std::move(assignment);
    return false;
  }
  else if(dest.id() == ID_address_of)
  {
    pointer_typet ptr_type = to_pointer_type(dest.type());

    // the address of a symbol whose type changed: take the address of the
    // symbol with its final type and cast that pointer
    if(
      const auto symbol =
        expr_try_dynamic_cast<symbol_exprt>(to_address_of_expr(dest).object()))
    {
      expr_mapt::const_iterator it = expr_map.find(symbol->identifier());
      if(it != expr_map.end() && it->second.type() != symbol->type())
      {
        dest = typecast_exprt::conditional_cast(
          address_of_exprt{it->second}, std::move(ptr_type));
        return false;
      }
    }

    result &= replace_symbolt::replace(dest);

    address_of_exprt address_of = to_address_of_expr(dest);
    if(address_of.object().type() != ptr_type.base_type())
    {
      to_pointer_type(address_of.type()).base_type() =
        address_of.object().type();
      dest = typecast_exprt{address_of, std::move(ptr_type)};
      result = true;
    }

    return result;
  }

  return replace_symbolt::replace(dest);
}

bool casting_replace_symbolt::replace_symbol_expr(symbol_exprt &s) const
{
  expr_mapt::const_iterator it = expr_map.find(s.identifier());

  if(it == expr_map.end())
    return true;

  const exprt &e = it->second;

  // goto binaries from other producers (e.g., Kani) may lack source locations
  source_locationt previous_source_location{s.source_location()};
  if(e.type().id() == ID_array || e.type().id() == ID_code)
    static_cast<exprt &>(s) = e;
  else if(is_aggregate(e.type()) || is_aggregate(s.type()))
  {
    // a typecast cannot convert aggregates, and would not be an lvalue;
    // access the object through a pointer of the expected type instead
    if(e.type() == s.type())
      static_cast<exprt &>(s) = e;
    else
    {
      typet type = s.type();
      static_cast<exprt &>(s) = dereference_exprt{
        typecast_exprt{address_of_exprt{e}, pointer_type(type)}};
    }
  }
  else
  {
    typet type = s.type();
    static_cast<exprt &>(s) = typecast_exprt::conditional_cast(e, type);
  }
  if(previous_source_location.is_not_nil())
    s.add_source_location() = std::move(previous_source_location);

  return false;
}
