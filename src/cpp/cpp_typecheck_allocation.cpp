/*******************************************************************\

Module: C++ Language Type Checking

Author: Kiro

\*******************************************************************/

/// \file
/// C++ Language Type Checking: the allocation function of a new-expression
/// and the deallocation function of a delete-expression

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/std_types.h>
#include <util/symbol_table_base.h>

#include <ansi-c/padding.h>

#include "cpp_sfinae_context.h"
#include "cpp_typecheck.h"

#include <algorithm>
#include <unordered_set>

/// \return whether \p type is std::size_t, the type of the first parameter
///   of an allocation function ([basic.stc.dynamic.allocation]/1)
static bool is_size_parameter(const typet &type)
{
  return type.id() == ID_unsignedbv &&
         to_unsignedbv_type(type).get_width() == size_type().get_width();
}

/// \return whether \p type is std::align_val_t ([new.syn])
static bool is_align_val_parameter(const typet &type)
{
  return type.id() == ID_c_enum_tag &&
         to_c_enum_tag_type(type).get_identifier() == "std::tag-align_val_t";
}

/// \return whether \p type is `const std::nothrow_t &` ([new.syn])
static bool is_nothrow_parameter(const typet &type)
{
  if(!is_reference(type))
    return false;
  const typet &base = to_reference_type(type).base_type();
  return base.id() == ID_struct_tag &&
         to_struct_tag_type(base).get_identifier() == "std::tag-nothrow_t";
}

/// \return whether \p type is std::destroying_delete_t ([new.syn])
static bool is_destroying_delete_parameter(const typet &type)
{
  return type.id() == ID_struct_tag &&
         to_struct_tag_type(type).get_identifier() ==
           "std::tag-destroying_delete_t";
}

/// \return whether \p type is `void *` (not a reference)
static bool is_pointer_to_void(const typet &type)
{
  return type.id() == ID_pointer && !is_reference(type) &&
         to_pointer_type(type).base_type().id() == ID_empty;
}

/// \return whether \p symbol declares a function of the global scope (not a
///   class member, not in a namespace) named \p operator_name
static bool
is_global_function(const symbolt &symbol, const std::string &operator_name)
{
  if(symbol.type.id() != ID_code)
    return false;
  if(!symbol.type.get(ID_C_member_name).empty())
    return false;
  // the identifier of a global function is its name followed by its
  // signature; one declared in a namespace has the namespace prefix
  const std::string &name = id2string(symbol.name);
  return name.compare(0, operator_name.size() + 1, operator_name + "(") == 0;
}

/// N5008 [new.delete.single]/1-12, [new.delete.array]/1-11: the replaceable
/// global allocation functions take the size, optionally the alignment,
/// optionally a `const std::nothrow_t &`.
static bool is_replaceable_allocation_function(const symbolt &symbol)
{
  if(
    !is_global_function(symbol, "operatorcpp_new") &&
    !is_global_function(symbol, "operatorcpp_new[]"))
  {
    return false;
  }
  const auto &parameters = to_code_type(symbol.type).parameters();
  std::size_t i = 0;
  if(i == parameters.size() || !is_size_parameter(parameters[i].type()))
    return false;
  ++i;
  if(i < parameters.size() && is_align_val_parameter(parameters[i].type()))
    ++i;
  if(i < parameters.size() && is_nothrow_parameter(parameters[i].type()))
    ++i;
  return i == parameters.size();
}

/// N5008 [new.delete.placement]/2, /5: the reserved placement allocation
/// functions `operator new(std::size_t, void *)` and its array form, which
/// return their pointer argument and may not be displaced ([new.delete.
/// placement]/1)
static bool is_reserved_placement_allocation_function(const symbolt &symbol)
{
  if(
    !is_global_function(symbol, "operatorcpp_new") &&
    !is_global_function(symbol, "operatorcpp_new[]"))
  {
    return false;
  }
  const auto &parameters = to_code_type(symbol.type).parameters();
  return parameters.size() == 2 && is_size_parameter(parameters[0].type()) &&
         is_pointer_to_void(parameters[1].type());
}

/// N5008 [basic.align]/3: the alignment that the implementation guarantees
/// without an alignment argument, __STDCPP_DEFAULT_NEW_ALIGNMENT__
/// ([cpp.predefined]/1); a type with a stricter alignment has new-extended
/// alignment.  The values are those the compilers predefine: 16 for GCC on
/// any target, twice the size of a pointer for Clang and Visual Studio.
static mp_integer default_new_alignment()
{
  if(config.ansi_c.mode == configt::ansi_ct::flavourt::GCC)
    return 16;
  return 2 * config.ansi_c.pointer_width / config.ansi_c.char_width;
}

/// N5008 [expr.new]/21: the array allocation overhead, the Itanium C++
/// ABI's array cookie: the size of std::size_t, or the alignment of the
/// elements if that is larger, so that they stay aligned
static mp_integer array_cookie_size(const mp_integer &element_alignment)
{
  return std::max(
    mp_integer{size_type().get_width() / config.ansi_c.char_width},
    element_alignment);
}

/// N5008 [basic.stc.dynamic.deallocation]/3: a usual deallocation function
/// takes `void *` (or, for a destroying operator delete, a pointer to its
/// class followed by std::destroying_delete_t), optionally the size,
/// optionally the alignment, and is not a template instance.
static bool is_usual_deallocation_function(
  const symbolt &symbol,
  bool &destroying,
  bool &sized,
  bool &aligned)
{
  if(symbol.type.id() != ID_code || symbol.type.get_bool(ID_C_template))
    return false;
  const auto &parameters = to_code_type(symbol.type).parameters();
  std::size_t i = 0;
  destroying = parameters.size() >= 2 &&
               parameters[0].type().id() == ID_pointer &&
               !is_reference(parameters[0].type()) &&
               is_destroying_delete_parameter(parameters[1].type());
  if(destroying)
    i = 2;
  else if(!parameters.empty() && is_pointer_to_void(parameters[0].type()))
    i = 1;
  else
    return false;
  sized = i < parameters.size() && is_size_parameter(parameters[i].type());
  if(sized)
    ++i;
  aligned =
    i < parameters.size() && is_align_val_parameter(parameters[i].type());
  if(aligned)
    ++i;
  return i == parameters.size();
}

/// \return a name that searches the operator \p operator_id in the class
///   \p class_id, or in the global scope if \p class_id is empty
static cpp_namet
qualified_operator_name(const irep_idt &class_id, const irep_idt &operator_id)
{
  cpp_namet name;
  if(class_id.empty())
    name.get_sub().push_back(irept{ID_scope_resolution});
  else
  {
    // the class's identifier: resolve_scope finds it in the id map
    cpp_namet::namet class_name{class_id};
    name.get_sub().push_back(class_name);
    name.get_sub().push_back(irept{ID_scope_resolution});
  }
  name.get_sub().push_back(irept{ID_operator});
  name.get_sub().push_back(irept{operator_id});
  return name;
}

/// \return whether a search for \p base_name in the scope of the class
///   \p class_id ([class.member.lookup]) finds a declaration
bool cpp_typecheckt::class_scope_declares(
  const irep_idt &class_id,
  const irep_idt &base_name)
{
  const auto it = cpp_scopes.id_map.find(class_id);
  if(it == cpp_scopes.id_map.end())
    return false;
  return !static_cast<cpp_scopet &>(*it->second)
            .lookup(base_name, cpp_scopet::QUALIFIED)
            .empty();
}

/// N5008 [expr.new]/12-13, /20: select the allocation function of the
/// new-expression \p expr (type-checked except for the allocation), whose
/// allocated type is \p allocated_type, by overload resolution on the call
/// `operator new(size, [alignment,] placement-args...)` (`operator new[]`
/// for an array).  The new-expression keeps the built-in lowering when the
/// selected function is a replaceable global allocation function, whose
/// call an implementation may omit ([expr.new]/14), or the reserved
/// placement form (its single operand being the converted pointer
/// argument).  Any other function -- a class-specific one ([class.free]),
/// or a global one with other parameters -- is called: the call is
/// recorded as ID_allocation_function, with a placeholder for the size,
/// which goto conversion computes.
void cpp_typecheckt::resolve_allocation_function(
  exprt &expr,
  const typet &allocated_type)
{
  const bool is_array = expr.get(ID_statement) == ID_cpp_new_array;
  const irep_idt operator_id = is_array ? ID_cpp_new_array : ID_cpp_new;
  const irep_idt base_name = is_array ? "operatorcpp_new[]" : "operatorcpp_new";
  const source_locationt &source_location = expr.source_location();

  // [expr.new]/13: the class whose scope is searched first
  typet element_type = allocated_type;
  while(element_type.id() == ID_array)
    element_type = to_array_type(element_type).element_type();
  irep_idt class_id;
  if(
    !expr.get_bool(ID_C_global_scope) && element_type.id() == ID_struct_tag &&
    class_scope_declares(
      to_struct_tag_type(element_type).get_identifier(), base_name))
  {
    class_id = to_struct_tag_type(element_type).get_identifier();
  }
  cpp_namet operator_name = qualified_operator_name(class_id, operator_id);
  operator_name.add(ID_C_source_location) = source_location;
  for(auto &component : operator_name.get_sub())
    component.add(ID_C_source_location) = source_location;
  const exprt name =
    static_cast<const exprt &>(static_cast<const irept &>(operator_name));

  // [expr.new]/20: the size, then the alignment if the type has
  // new-extended alignment, then the placement arguments; if that finds no
  // function, without (resp. with) the alignment
  const exprt size_argument =
    side_effect_expr_nondett{size_type(), source_location};
  std::optional<exprt> alignment_argument;
  bool new_extended_alignment = false;
  if(config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP17)
  {
    const mp_integer alignment_value = alignment(allocated_type, *this).get();
    new_extended_alignment = alignment_value > default_new_alignment();
    alignment_argument = typecast_exprt{
      from_integer(alignment_value, size_type()),
      c_enum_tag_typet{"std::tag-align_val_t"}};
  }
  const exprt::operandst placement_arguments = expr.operands();
  auto argument_list = [&](bool with_alignment)
  {
    exprt::operandst arguments{size_argument};
    if(with_alignment)
      arguments.push_back(*alignment_argument);
    for(const auto &argument : placement_arguments)
      arguments.push_back(already_typechecked_exprt{argument});
    return arguments;
  };
  std::vector<bool> attempts{new_extended_alignment};
  if(alignment_argument.has_value())
    attempts.push_back(!new_extended_alignment);

  std::optional<side_effect_expr_function_callt> call;
  for(const bool with_alignment : attempts)
  {
    side_effect_expr_function_callt attempt{
      name, argument_list(with_alignment), typet{}, source_location};
    try
    {
      sfinae_contextt guard{*this};
      typecheck_side_effect_function_call(attempt);
    }
    catch(...)
    {
      continue;
    }
    call = std::move(attempt);
    break;
  }
  if(!call.has_value())
  {
    // diagnose the first form ([expr.new]/20: the program is ill-formed)
    side_effect_expr_function_callt attempt{
      name, argument_list(attempts.front()), typet{}, source_location};
    typecheck_side_effect_function_call(attempt);
    error().source_location = source_location;
    error() << "no matching allocation function" << eom;
    throw 0;
  }

  const exprt &function = call->function();
  const symbolt *selected =
    function.id() == ID_symbol
      ? symbol_table.lookup(to_symbol_expr(function).get_identifier())
      : nullptr;
  if(selected == nullptr)
  {
    error().source_location = source_location;
    error() << "allocation function is not a function" << eom;
    throw 0;
  }

  if(is_replaceable_allocation_function(*selected))
  {
    // [expr.new]/14: the call is omitted, the storage provided by the
    // implementation (__new, __new_array)
    expr.operands().clear();
    return;
  }
  if(is_reserved_placement_allocation_function(*selected))
  {
    // the converted pointer argument
    expr.operands() = {call->arguments().back()};
    return;
  }

  // [expr.new]/22: a non-throwing allocation function indicates failure by
  // returning null
  needed_exception_specification(selected->name);
  const typet &selected_type = symbol_table.lookup_ref(selected->name).type;
  if(
    selected_type.get_bool("#C_noexcept") ||
    selected_type.get_bool(ID_noexcept))
  {
    expr.set("#allocation_noexcept", true);
  }
  // [expr.new]/21: an array allocation may request more than the elements
  // need; it stores the number of elements in front of them (the Itanium
  // C++ ABI's array cookie) when the class's own allocation function is
  // used and the elements have a non-trivial destructor, so that a
  // delete-expression using the class's deallocation function knows how
  // many to destroy
  if(is_array && !class_id.empty())
  {
    exprt element(ID_new_object, element_type);
    element.set(ID_C_lvalue, true);
    if(cpp_destructor(source_location, element, false).has_value())
    {
      const mp_integer cookie =
        array_cookie_size(alignment(element_type, *this).get());
      expr.add("#array_cookie") = from_integer(cookie, size_type());
    }
  }
  resolve_new_expression_deallocation(expr, *selected, element_type);
  expr.operands().clear();
  expr.add(ID_allocation_function) = std::move(*call);
}

/// N5008 [expr.new]/27-30: the deallocation function that the new-expression
/// \p expr calls if the initialization of the object terminates by throwing
/// an exception, recorded as ID_deallocation_function with the arguments
/// besides the pointer (none, but "#deallocation_placement" for a placement
/// deallocation function, which receives the placement arguments again).
/// \p allocation_function is the allocation function called, \p element_type
/// the allocated (element) type.
void cpp_typecheckt::resolve_new_expression_deallocation(
  exprt &expr,
  const symbolt &allocation_function,
  const typet &element_type)
{
  const bool is_array = expr.get(ID_statement) == ID_cpp_new_array;
  const irep_idt base_name =
    is_array ? "operatorcpp_delete[]" : "operatorcpp_delete";
  const source_locationt &source_location = expr.source_location();

  // [expr.new]/28: the class scope unless the expression begins with `::',
  // the global scope otherwise or if nothing is found
  cpp_scopet::id_sett found;
  bool class_scope = false;
  if(!expr.get_bool(ID_C_global_scope) && element_type.id() == ID_struct_tag)
  {
    const auto it =
      cpp_scopes.id_map.find(to_struct_tag_type(element_type).get_identifier());
    if(it != cpp_scopes.id_map.end())
    {
      found = static_cast<cpp_scopet &>(*it->second)
                .lookup(base_name, cpp_scopet::QUALIFIED);
      class_scope = !found.empty();
    }
  }
  if(found.empty())
    found =
      cpp_scopes.get_root_scope().lookup(base_name, cpp_scopet::QUALIFIED);

  const auto &allocation_parameters =
    to_code_type(allocation_function.type).parameters();
  if(!expr.operands().empty())
  {
    // [expr.new]/29: a placement deallocation function matches a placement
    // allocation function if it has the same number of parameters and all
    // parameter types but the first are identical; it is called only if the
    // match is unique
    const symbolt *match = nullptr;
    std::size_t matches = 0;
    for(const auto &id : found)
    {
      const symbolt *symbol = symbol_table.lookup(id->identifier);
      if(symbol == nullptr || symbol->type.id() != ID_code)
        continue;
      const auto &parameters = to_code_type(symbol->type).parameters();
      if(
        parameters.size() != allocation_parameters.size() ||
        parameters.empty() || !is_pointer_to_void(parameters[0].type()))
      {
        continue;
      }
      bool identical = true;
      for(std::size_t i = 1; i < parameters.size(); ++i)
      {
        if(parameters[i].type() != allocation_parameters[i].type())
          identical = false;
      }
      if(identical)
      {
        match = symbol;
        ++matches;
      }
    }
    if(matches != 1)
      return;
    // [expr.new]/29: ill-formed if that is a usual deallocation function
    bool destroying, sized, aligned;
    if(is_usual_deallocation_function(*match, destroying, sized, aligned))
    {
      error().source_location = source_location;
      error() << "the usual deallocation function '" << match->display_name()
              << "' matches the placement allocation function '"
              << allocation_function.display_name() << "'" << eom;
      throw 0;
    }
    expr.add(ID_deallocation_function) = match->symbol_expr();
    expr.set("#deallocation_placement", true);
    return;
  }

  // [expr.new]/29: for a non-placement allocation function the usual
  // deallocation function, as for a delete-expression ([expr.delete]/9),
  // but not a destroying operator delete: there is no object to destroy
  if(!class_scope)
  {
    // the global usual deallocation functions are the replaceable ones
    // (built in: __delete, __delete_array)
    expr.add(ID_deallocation_function) =
      lookup(is_array ? "__delete_array" : "__delete").symbol_expr();
    return;
  }
  const auto selected = select_usual_deallocation_function(
    found, element_type, false, source_location);
  if(!selected.has_value())
    return;
  expr.add(ID_deallocation_function) = selected->symbol->symbol_expr();
  if(selected->sized)
    expr.set("#deallocation_sized", true);
  irept &arguments = expr.add(ID_arguments);
  for(auto &argument :
      usual_deallocation_arguments(*selected, element_type, source_location))
  {
    arguments.get_sub().push_back(std::move(argument));
  }
}

/// N5008 [expr.delete]/8-9: select among the declarations \p found by the
/// search for a deallocation function the usual deallocation function to
/// call for an object of type \p element_type.  \p allow_destroying:
/// whether a destroying operator delete is a candidate (not for the
/// deallocation of a new-expression whose initialization throws, which has
/// no object to destroy).
/// \return the function, or nothing if \p found has no usual deallocation
///   function
std::optional<cpp_typecheckt::usual_deallocationt>
cpp_typecheckt::select_usual_deallocation_function(
  const cpp_scopet::id_sett &found,
  const typet &element_type,
  bool allow_destroying,
  const source_locationt &source_location)
{
  // [expr.delete]/8: only the usual deallocation functions are candidates
  std::vector<usual_deallocationt> candidates;
  for(const auto &id : found)
  {
    const symbolt *symbol = symbol_table.lookup(id->identifier);
    usual_deallocationt candidate{symbol, false, false, false};
    if(
      symbol != nullptr &&
      is_usual_deallocation_function(
        *symbol, candidate.destroying, candidate.sized, candidate.aligned) &&
      (allow_destroying || !candidate.destroying))
    {
      candidates.push_back(candidate);
    }
  }
  if(candidates.empty())
    return {};

  // [expr.delete]/9.1: a destroying operator delete is preferred
  if(std::any_of(
       candidates.begin(),
       candidates.end(),
       [](const usual_deallocationt &c) { return c.destroying; }))
  {
    candidates.erase(
      std::remove_if(
        candidates.begin(),
        candidates.end(),
        [](const usual_deallocationt &c) { return !c.destroying; }),
      candidates.end());
  }
  // [expr.delete]/9.2: a function with an alignment parameter if the type
  // has new-extended alignment, one without otherwise
  const bool new_extended_alignment =
    config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP17 &&
    alignment(element_type, *this).get() > default_new_alignment();
  if(std::any_of(
       candidates.begin(),
       candidates.end(),
       [&](const usual_deallocationt &c)
       { return c.aligned == new_extended_alignment; }))
  {
    candidates.erase(
      std::remove_if(
        candidates.begin(),
        candidates.end(),
        [&](const usual_deallocationt &c)
        { return c.aligned != new_extended_alignment; }),
      candidates.end());
  }
  // [expr.delete]/9.3-9.4: of the functions of a class scope, the one
  // without a size parameter
  if(candidates.size() > 1)
  {
    candidates.erase(
      std::remove_if(
        candidates.begin(),
        candidates.end(),
        [](const usual_deallocationt &c) { return c.sized; }),
      candidates.end());
  }
  if(candidates.size() != 1)
  {
    error().source_location = source_location;
    error() << "ambiguous deallocation function for '"
            << to_string(element_type) << "'" << eom;
    throw 0;
  }
  return candidates.front();
}

/// N5008 [expr.delete]/10: the arguments of a call of the usual deallocation
/// function \p selected besides the pointer: an unspecified value of type
/// std::destroying_delete_t, the size of an object of type \p element_type
/// (that of an array is computed by goto conversion), and its alignment, as
/// far as the function takes them.
exprt::operandst cpp_typecheckt::usual_deallocation_arguments(
  const usual_deallocationt &selected,
  const typet &element_type,
  const source_locationt &source_location)
{
  exprt::operandst arguments;
  const auto &parameters = to_code_type(selected.symbol->type).parameters();
  std::size_t i = 1;
  if(selected.destroying)
  {
    arguments.push_back(
      side_effect_expr_nondett{parameters[i].type(), source_location});
    ++i;
  }
  if(selected.sized)
  {
    auto size = size_of_expr(element_type, *this);
    if(!size.has_value())
    {
      error().source_location = source_location;
      error() << "size of deallocated object is not known" << eom;
      throw 0;
    }
    arguments.push_back(
      typecast_exprt::conditional_cast(*size, parameters[i].type()));
    ++i;
  }
  if(selected.aligned)
  {
    arguments.push_back(typecast_exprt{
      from_integer(alignment(element_type, *this).get(), size_type()),
      parameters[i].type()});
  }
  return arguments;
}

/// N5008 [expr.delete]/7-10: select the deallocation function of the
/// delete-expression \p expr whose operand points to \p deleted_type.  The
/// search starts in the scope of a class \p deleted_type unless the
/// expression begins with `::`; the global usual deallocation functions
/// are all replaceable, and a delete-expression using one keeps the
/// built-in lowering, which matches the omitted allocation of a
/// new-expression ([expr.delete]/6.3).  A class-specific one is recorded
/// as ID_deallocation_function, with the arguments it takes besides the
/// pointer.  For a class with a virtual destructor this is the selection
/// for an object of the static type; resolve_dynamic_deallocation adds the
/// selections for the other dynamic types ([expr.delete]/8.1).
void cpp_typecheckt::resolve_deallocation_function(
  exprt &expr,
  const typet &deleted_type)
{
  const bool is_array = expr.get(ID_statement) == ID_cpp_delete_array;
  typet element_type = deleted_type;
  while(element_type.id() == ID_array)
    element_type = to_array_type(element_type).element_type();
  if(expr.get_bool(ID_C_global_scope) || element_type.id() != ID_struct_tag)
    return;
  const irep_idt &class_id = to_struct_tag_type(element_type).get_identifier();
  const irep_idt base_name =
    is_array ? "operatorcpp_delete[]" : "operatorcpp_delete";
  const auto scope_it = cpp_scopes.id_map.find(class_id);
  if(scope_it == cpp_scopes.id_map.end())
    return;
  const auto found = static_cast<cpp_scopet &>(*scope_it->second)
                       .lookup(base_name, cpp_scopet::QUALIFIED);
  if(found.empty())
    return;

  const source_locationt &source_location = expr.source_location();
  const auto selected_opt = select_usual_deallocation_function(
    found, element_type, true, source_location);
  if(!selected_opt.has_value())
  {
    // [expr.delete]/8 Note 5: a class with only placement deallocation
    // functions makes the lookup set empty
    error().source_location = source_location;
    error() << "no usual deallocation function '"
            << (is_array ? "operator delete[]" : "operator delete")
            << "' in class '" << to_string(element_type) << "'" << eom;
    throw 0;
  }
  const usual_deallocationt &selected = *selected_opt;

  // [expr.delete]/9: the selected function shall be accessible
  const struct_typet &class_type = follow_tag(to_struct_tag_type(element_type));
  for(const auto &component : class_type.components())
  {
    if(
      component.get_name() == selected.symbol->name &&
      check_component_access(component, class_type))
    {
      error().source_location = source_location;
      error() << "deallocation function '" << selected.symbol->display_name()
              << "' is not accessible" << eom;
      throw 0;
    }
  }

  // [expr.delete]/10: the arguments besides the pointer
  exprt::operandst arguments =
    usual_deallocation_arguments(selected, element_type, source_location);
  if(selected.sized)
    expr.set("#deallocation_sized", true);

  expr.add(ID_deallocation_function) = selected.symbol->symbol_expr();
  irept &recorded_arguments = expr.add(ID_arguments);
  for(auto &argument : arguments)
    recorded_arguments.get_sub().push_back(std::move(argument));
  if(selected.destroying)
  {
    // [expr.delete]/5: no destructor is invoked
    expr.set("#destroying_delete", true);
    expr.set(ID_destructor, nil_exprt{});
  }

  // the array cookie, if the class's allocation function stores one
  // (resolve_allocation_function)
  if(is_array && class_scope_declares(class_id, "operatorcpp_new[]"))
  {
    const irept &destructor = expr.find(ID_destructor);
    if(destructor.is_not_nil())
    {
      const mp_integer cookie =
        array_cookie_size(alignment(element_type, *this).get());
      expr.add("#array_cookie") = from_integer(cookie, size_type());
    }
  }
}

/// \return whether \p type is a class type with a virtual destructor
///   ([class.dtor]/11: declared virtual, or overriding a virtual destructor
///   of a base class)
bool cpp_typecheckt::has_virtual_destructor(const typet &type)
{
  if(type.id() != ID_struct_tag)
    return false;
  const struct_typet &class_type = follow_tag(to_struct_tag_type(type));
  for(const auto &component : class_type.components())
  {
    if(
      component.type().id() == ID_code &&
      to_code_type(component.type()).return_type().id() == ID_destructor &&
      component.get_bool(ID_is_virtual))
    {
      return true;
    }
  }
  return false;
}

/// N5008 [class.dtor]/15: the non-array deallocation function determined at
/// the point of definition of the virtual destructor of the class
/// \p d_symbol, as if for `delete this' in a non-virtual destructor of the
/// class: the usual deallocation function that a search in the scope of the
/// class finds ([expr.delete]/8.2), else a global one, which is replaceable
/// and keeps the built-in lowering (`__delete'), as in
/// resolve_deallocation_function.  [expr.delete]/10: it receives the address
/// of the most derived object, a D object, and the size and alignment of D.
/// \return the case for an object of class D as `#dynamic_deallocations'
///   records it (see resolve_dynamic_deallocation), with `true' as its
///   condition; nothing if the search finds no usual deallocation function,
///   or several (then the program is ill-formed, [class.dtor]/15), or a
///   destroying operator delete of a class that is not a unique base of D
std::optional<exprt> cpp_typecheckt::class_deallocation(
  const symbolt &d_symbol,
  const source_locationt &source_location)
{
  const struct_tag_typet d_type{d_symbol.name};
  const auto scope_it = cpp_scopes.id_map.find(d_symbol.name);
  if(scope_it == cpp_scopes.id_map.end())
    return {};
  const auto found = static_cast<cpp_scopet &>(*scope_it->second)
                       .lookup("operatorcpp_delete", cpp_scopet::QUALIFIED);
  // the address of the deleted object, the most derived one: a placeholder
  // that goto conversion replaces (convert_cpp_delete)
  const exprt deleted_object{ID_new_object, pointer_type(empty_typet{})};

  exprt result{ID_cpp_dynamic_deallocation};
  if(found.empty())
  {
    result.add_to_operands(
      true_exprt{}, lookup("__delete").symbol_expr(), exprt{deleted_object});
    return result;
  }

  std::optional<usual_deallocationt> selected;
  exprt::operandst arguments;
  try
  {
    sfinae_contextt sfinae_guard{*this};
    selected =
      select_usual_deallocation_function(found, d_type, true, source_location);
    if(selected.has_value())
    {
      arguments =
        usual_deallocation_arguments(*selected, d_type, source_location);
    }
  }
  catch(...)
  {
    return {};
  }
  if(!selected.has_value())
    return {};

  const auto &parameters = to_code_type(selected->symbol->type).parameters();
  exprt pointer =
    typecast_exprt::conditional_cast(deleted_object, parameters.front().type());
  if(selected->destroying)
  {
    // [basic.stc.dynamic.deallocation]/3: the first parameter of a
    // destroying operator delete of class E has type E *; the D object
    // converted to its E base
    const typet &e_type =
      to_pointer_type(parameters.front().type()).base_type();
    if(e_type.id() != ID_struct_tag)
      return {};
    const auto e_subobjects = base_subobjects(
      to_struct_type(d_symbol.type),
      to_struct_tag_type(e_type).get_identifier());
    if(e_subobjects.size() != 1)
      return {};
    pointer = typecast_exprt{
      plus_exprt{
        typecast_exprt{deleted_object, pointer_type(unsigned_char_type())},
        from_integer(e_subobjects.front().offset, signed_size_type())},
      parameters.front().type()};
    result.set("#destroying_delete", true);
  }
  result.add_to_operands(
    true_exprt{}, selected->symbol->symbol_expr(), std::move(pointer));
  for(auto &argument : arguments)
    result.add_to_operands(std::move(argument));
  return result;
}

/// N5008 [expr.delete]/8.1, /10, [class.dtor]/15: the single-object
/// delete-expression \p expr, whose operand points to a class T with a
/// virtual destructor, calls the deallocation function selected at the
/// point of definition of the destructor of the dynamic type D
/// (class_deallocation) with the address of the D object and, for a sized
/// or aligned one, the size and alignment of D.  resolve_deallocation_function
/// selected the function for an object of type T.  For each class D of the
/// translation unit derived from T (or T itself) whose selection differs,
/// the case is added to `#dynamic_deallocations': a node
/// ID_cpp_dynamic_deallocation with the condition that the operand points to
/// a T subobject of a D object (most_derived_classes, over a placeholder for
/// the operand), the function, the first argument (over a placeholder for
/// the address of the most derived object) and the further arguments, and
/// `#destroying_delete' for a destroying operator delete, which runs no
/// destructor ([expr.delete]/5).  Goto conversion evaluates the conditions
/// before the destructor runs.
///
/// An object of a class that the translation unit does not define, or one
/// whose selection class_deallocation does not determine, uses T's
/// selection.  So does every object when the classes cannot be told apart
/// by their vtable pointers, and an object whose class selects a function
/// that is not a destroying operator delete when T's selection is one (the
/// destructor call has been dropped).
/// \return whether a case was added
bool cpp_typecheckt::resolve_dynamic_deallocation(exprt &expr)
{
  expr.remove("#dynamic_deallocation");
  const exprt &operand = to_unary_expr(expr).op();
  const exprt placeholder{ID_new_object, operand.type()};
  const auto classes = most_derived_classes(
    placeholder, [](const struct_typet &) { return true; });
  if(!classes.has_value())
    return false;
  // two classes whose objects cannot be told apart
  std::unordered_set<exprt, irep_hash> conditions_seen;
  for(const auto &d_class : *classes)
  {
    for(const auto &subobject : d_class.subobjects)
    {
      if(!conditions_seen.insert(subobject.second).second)
        return false;
    }
  }

  const source_locationt &source_location = expr.source_location();
  const bool static_destroying = expr.get_bool("#destroying_delete");
  // T's selection, as class_deallocation would record it
  const exprt &static_function =
    static_cast<const exprt &>(expr.find(ID_deallocation_function));
  const exprt static_function_or_builtin = static_function.is_nil()
                                             ? lookup("__delete").symbol_expr()
                                             : static_function;
  const irept::subt &static_arguments = expr.find(ID_arguments).get_sub();

  irept cases;
  for(const auto &d_class : *classes)
  {
    auto dynamic = class_deallocation(d_class.symbol, source_location);
    if(!dynamic.has_value())
      continue;
    const bool destroying = dynamic->get_bool("#destroying_delete");
    const exprt::operandst &operands = dynamic->operands();
    if(
      destroying == static_destroying &&
      operands[1] == static_function_or_builtin &&
      std::equal(
        operands.begin() + 3,
        operands.end(),
        static_arguments.begin(),
        static_arguments.end()))
    {
      continue;
    }
    if(static_destroying && !destroying)
      continue;
    exprt::operandst is_d;
    for(const auto &subobject : d_class.subobjects)
      is_d.push_back(subobject.second);
    dynamic->operands()[0] = disjunction(is_d);
    cases.get_sub().push_back(std::move(*dynamic));
  }
  if(cases.get_sub().empty())
    return false;
  expr.add("#dynamic_deallocations") = std::move(cases);
  return true;
}

/// Whether \p expr contains a delete-expression marked for
/// resolve_dynamic_deallocation.
static bool has_dynamic_deallocation(const exprt &expr)
{
  if(expr.get_bool("#dynamic_deallocation"))
    return true;
  for(const auto &op : expr.operands())
  {
    if(has_dynamic_deallocation(op))
      return true;
  }
  return false;
}

/// Apply resolve_dynamic_deallocation to the marked delete-expressions in
/// \p expr.
/// \return whether a case was added
bool cpp_typecheckt::resolve_dynamic_deallocations(exprt &expr)
{
  bool added = false;
  for(auto &op : expr.operands())
  {
    if(has_dynamic_deallocation(op) && resolve_dynamic_deallocations(op))
      added = true;
  }
  if(expr.get_bool("#dynamic_deallocation"))
    added = resolve_dynamic_deallocation(expr) || added;
  return added;
}

/// Resolve the marked delete-expressions (resolve_dynamic_deallocation) once
/// every class of the translation unit is known.  The deallocation
/// functions the cases name are odr-used ([class.dtor]/15,
/// [basic.def.odr]/7): instantiate those that are members of class template
/// specializations ([temp.inst]/4), and resolve the delete-expressions that
/// their bodies, and the bodies they instantiate in turn, contain.
void cpp_typecheckt::resolve_dynamic_deallocations()
{
  while(dynamic_deallocations_pending)
  {
    dynamic_deallocations_pending = false;
    std::vector<irep_idt> names;
    for(const auto &entry : symbol_table)
    {
      if(
        !entry.second.is_type && entry.second.value.is_not_nil() &&
        has_dynamic_deallocation(entry.second.value))
      {
        names.push_back(entry.first);
      }
    }
    bool added = false;
    for(const auto &name : names)
    {
      if(resolve_dynamic_deallocations(
           symbol_table.get_writeable_ref(name).value))
      {
        added = true;
      }
    }
    if(!added)
      break;
    typecheck_method_bodies();
    do_not_typechecked();
  }
}
