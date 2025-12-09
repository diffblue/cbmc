/*******************************************************************\

Module: Abstract Interpretation

Author: Martin Brain

Date: April 2016

\*******************************************************************/

#include "variable_sensitivity_domain.h"

#include <util/cprover_prefix.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table_base.h>

#include "full_struct_abstract_object.h"
#include "write_location_context.h"

#include <algorithm>

#ifdef DEBUG
#  include <iostream>
#endif

void variable_sensitivity_domaint::transform(
  const irep_idt &function_from,
  trace_ptrt trace_from,
  const irep_idt &function_to,
  trace_ptrt trace_to,
  ai_baset &ai,
  const namespacet &ns)
{
  locationt from{trace_from->current_location()};
  locationt to{trace_to->current_location()};

#ifdef DEBUG
  std::cout << "Transform from/to:\n";
  std::cout << from->location_number << " --> " << to->location_number << '\n';
#endif

  const goto_programt::instructiont &instruction = *from;
  switch(instruction.type())
  {
  case DECL:
  {
    abstract_object_pointert top_object =
      abstract_state
        .abstract_object_factory(
          instruction.decl_symbol().type(), ns, true, false)
        ->write_location_context(from);
    abstract_state.assign(instruction.decl_symbol(), top_object, ns);
  }
  // We now store top.
  break;

  case DEAD:
    // Remove symbol from map, the only time this occurs now (keep TOP.)
    // It should be the case that DEAD only provides symbols for deletion.
    abstract_state.erase(instruction.dead_symbol());
    break;

  case ASSIGN:
  {
    // TODO : check return values
    abstract_object_pointert rhs =
      abstract_state.eval(instruction.assign_rhs(), ns)
        ->write_location_context(from);
    abstract_state.assign(instruction.assign_lhs(), rhs, ns);
  }
  break;

  case GOTO:
  {
    if(flow_sensitivity == flow_sensitivityt::sensitive)
    {
      // Get the next line
      locationt next = from;
      next++;
      // Is this a GOTO to the next line (i.e. pointless)
      if(next != from->get_target())
      {
        if(to == from->get_target())
        {
          // The AI is exploring the branch where the jump is taken
          assume(instruction.condition(), ns);
        }
        else
        {
          // Exploring the path where the jump is not taken - therefore assume
          // the condition is false
          assume(not_exprt(instruction.condition()), ns);
        }
      }
      // ignore jumps to the next line, we can assume nothing
    }
  }
  break;

  case ASSUME:
    assume(instruction.condition(), ns);
    break;

  case FUNCTION_CALL:
  {
    transform_function_call(from, to, ai, ns);
    break;
  }

  case END_FUNCTION:
  {
    // erase parameters

    const irep_idt id = function_from;
    const symbolt &symbol = ns.lookup(id);

    const code_typet &type = to_code_type(symbol.type);

    for(const auto &param : type.parameters())
    {
      // Top the arguments to the function
      abstract_state.assign(
        symbol_exprt(param.get_identifier(), param.type()),
        abstract_state.abstract_object_factory(param.type(), ns, true, false),
        ns);
    }

    break;
  }

    /***************************************************************/

  case ASSERT:
    // Conditions on the program, do not alter the data or information
    // flow and thus can be ignored.
    // Checking of assertions can only be reasonably done once the fix-point
    // has been computed, i.e. after all of the calls to transform.
    break;

  case SKIP:
  case LOCATION:
    // Can ignore
    break;

  case SET_RETURN_VALUE:
    throw "the SET_RETURN_VALUE instructions should be removed first";

  case START_THREAD:
  case END_THREAD:
  case ATOMIC_BEGIN:
  case ATOMIC_END:
    throw "threading not supported";

  case THROW:
  case CATCH:
    throw "exceptions not handled";

  case OTHER:
    //    throw "other";
    break;

  case NO_INSTRUCTION_TYPE:
    break;
  case INCOMPLETE_GOTO:
    break;
  default:
    throw "unrecognised instruction type";
  }

  DATA_INVARIANT(abstract_state.verify(), "Structural invariant");
}

void variable_sensitivity_domaint::output(
  std::ostream &out,
  const ai_baset &ai,
  const namespacet &ns) const
{
  abstract_state.output(out, ai, ns);
}

exprt variable_sensitivity_domaint::to_predicate() const
{
  return abstract_state.to_predicate();
}

exprt variable_sensitivity_domaint::to_predicate(
  const exprt &expr,
  const namespacet &ns) const
{
  auto result = abstract_state.eval(expr, ns);
  return result->to_predicate(expr);
}

exprt variable_sensitivity_domaint::to_predicate(
  const exprt::operandst &exprs,
  const namespacet &ns) const
{
  if(exprs.empty())
    return false_exprt();
  if(exprs.size() == 1)
    return to_predicate(exprs.front(), ns);

  auto predicates = std::vector<exprt>{};
  std::transform(
    exprs.cbegin(),
    exprs.cend(),
    std::back_inserter(predicates),
    [this, &ns](const exprt &expr) { return to_predicate(expr, ns); });
  return and_exprt(predicates);
}

void variable_sensitivity_domaint::make_bottom()
{
  abstract_state.make_bottom();
  return;
}

void variable_sensitivity_domaint::make_top()
{
  abstract_state.make_top();
}

bool variable_sensitivity_domaint::merge(
  const variable_sensitivity_domaint &b,
  trace_ptrt from,
  trace_ptrt to)
{
#ifdef DEBUG
  std::cout << "Merging from/to:\n "
            << from->current_location()->location_number << " --> "
            << to->current_location()->location_number << '\n';
#endif
  auto widen_mode =
    from->should_widen(*to) ? widen_modet::could_widen : widen_modet::no;
  // Use the abstract_environment merge
  bool any_changes =
    abstract_state.merge(b.abstract_state, to->current_location(), widen_mode);

  DATA_INVARIANT(abstract_state.verify(), "Structural invariant");
  return any_changes;
}

bool variable_sensitivity_domaint::ai_simplify(
  exprt &condition,
  const namespacet &ns) const
{
  abstract_object_pointert res = abstract_state.eval(condition, ns);
  exprt c = res->to_constant();

  if(c.id() == ID_nil)
  {
    bool no_simplification = true;

    // Try to simplify recursively any child operations
    for(exprt &op : condition.operands())
    {
      no_simplification &= ai_simplify(op, ns);
    }

    return no_simplification;
  }
  else
  {
    bool condition_changed = (condition != c);
    condition = c;
    return !condition_changed;
  }
}

bool variable_sensitivity_domaint::is_bottom() const
{
  return abstract_state.is_bottom();
}

bool variable_sensitivity_domaint::is_top() const
{
  return abstract_state.is_top();
}

void variable_sensitivity_domaint::transform_function_call(
  locationt from,
  locationt to,
  ai_baset &ai,
  const namespacet &ns)
{
  PRECONDITION(from->type() == FUNCTION_CALL);

  const exprt &function = from->call_function();

  const locationt next = std::next(from);

  if(function.id() == ID_symbol)
  {
    // called function identifier
    const symbol_exprt &symbol_expr = to_symbol_expr(function);
    const irep_idt function_id = symbol_expr.identifier();

    const code_function_callt::argumentst &called_arguments =
      from->call_arguments();

    if(to->location_number == next->location_number)
    {
      if(ignore_function_call_transform(function_id))
      {
        return;
      }

      if(0) // Sound on opaque function calls
      {
        abstract_state.havoc("opaque function call");
      }
      else
      {
        // For any parameter that is a non-const pointer, top the value it is
        // pointing at.
        for(const exprt &called_arg : called_arguments)
        {
          if(
            called_arg.type().id() == ID_pointer &&
            !to_pointer_type(called_arg.type())
               .base_type()
               .get_bool(ID_C_constant))
          {
            abstract_object_pointert pointer_value =
              abstract_state.eval(called_arg, ns);

            CHECK_RETURN(pointer_value);

            // Write top to the pointer
            pointer_value->write(
              abstract_state,
              ns,
              std::stack<exprt>(),
              nil_exprt(),
              abstract_state.abstract_object_factory(
                to_pointer_type(called_arg.type()).base_type(),
                ns,
                true,
                false),
              false);
          }
        }

        // Top any global values
        for(const auto &symbol : ns.get_symbol_table().symbols)
        {
          if(symbol.second.is_static_lifetime)
          {
            abstract_state.assign(
              symbol_exprt(symbol.first, symbol.second.type),
              abstract_state.abstract_object_factory(
                symbol.second.type, ns, true, false),
              ns);
          }
        }
      }
    }
    else
    {
      // we have an actual call
      const symbolt &symbol = ns.lookup(function_id);
      const code_typet &code_type = to_code_type(symbol.type);
      const code_typet::parameterst &declaration_parameters =
        code_type.parameters();

      code_typet::parameterst::const_iterator parameter_it =
        declaration_parameters.begin();

      for(const exprt &called_arg : called_arguments)
      {
        if(parameter_it == declaration_parameters.end())
        {
          INVARIANT(
            code_type.has_ellipsis(), "Only case for insufficient args");
          break;
        }

        // Evaluate the expression that is being
        // passed into the function call (called_arg)
        abstract_object_pointert param_val =
          abstract_state.eval(called_arg, ns)->write_location_context(from);

        // Assign the evaluated value to the symbol associated with the
        // parameter of the function
        const symbol_exprt parameter_expr(
          parameter_it->get_identifier(), called_arg.type());
        abstract_state.assign(parameter_expr, param_val, ns);

        ++parameter_it;
      }

      // Too few arguments so invalid code
      DATA_INVARIANT(
        parameter_it == declaration_parameters.end(),
        "Number of arguments should match parameters");
    }
  }
  else
  {
    PRECONDITION(to == next);
    abstract_state.havoc("unknown opaque function call");
  }
}

bool variable_sensitivity_domaint::ignore_function_call_transform(
  const irep_idt &function_id) const
{
  static const std::set<irep_idt> ignored_internal_function = {
    CPROVER_PREFIX "set_must",
    CPROVER_PREFIX "get_must",
    CPROVER_PREFIX "set_may",
    CPROVER_PREFIX "get_may",
    CPROVER_PREFIX "cleanup",
    CPROVER_PREFIX "clear_may",
    CPROVER_PREFIX "clear_must"};

  return ignored_internal_function.find(function_id) !=
         ignored_internal_function.cend();
}

/// Decide whether the value of a part of an object (see
/// collect_modified_paths()) at the end of a function call must replace its
/// value at the call site.
///
/// The value at the call site is only kept if the call cannot have written
/// the part: its last write locations at the end of the callee are known and
/// none of them is an instruction that the call may execute. Comparing the
/// write locations at the start and at the end of the callee does not
/// suffice: the callee is analysed once, over the merge of all its call
/// sites, so its start state may already contain the callee's own write
/// locations, carried back to the caller by an earlier return. A write on
/// only some paths through the callee then leaves the set of write locations
/// unchanged.
///
/// In addition, merging the start value into the end value must not change
/// the end value. The value at the call site, which the start value
/// over-approximates, is then at least as precise as the end value. Otherwise,
/// for example if an assumption in the callee narrowed the value, the end
/// value is used.
///
/// Arrays, unions and other aggregates always count as written: a write to,
/// or the narrowing by an assumption of, one element or member replaces the
/// write locations of the whole aggregate, so they do not show whether other
/// elements or members were written. (Structs reach this function only if
/// they are top or not tracked field by field.)
/// \param start_value: The value at the start of the callee
/// \param end_value: The value at the end of the callee
/// \param is_callee_location: Holds for every instruction that the call may
///   execute
/// \return True if \p end_value must replace the value at the call site
static bool may_have_been_written(
  const abstract_object_pointert &start_value,
  const abstract_object_pointert &end_value,
  const std::function<bool(goto_programt::const_targett)> &is_callee_location)
{
  const irep_idt &type_id = end_value->type().id();
  if(
    type_id == ID_array || type_id == ID_vector || type_id == ID_complex ||
    type_id == ID_union || type_id == ID_union_tag || type_id == ID_struct ||
    type_id == ID_struct_tag)
  {
    return true;
  }

  const auto end_context =
    std::dynamic_pointer_cast<const write_location_contextt>(end_value);
  if(!end_context)
    return true;

  const auto locations = end_context->get_last_written_locations();
  if(
    locations.empty() ||
    std::any_of(locations.begin(), locations.end(), is_callee_location))
  {
    return true;
  }

  return end_value->has_been_modified(start_value) ||
         abstract_objectt::merge(end_value, start_value, widen_modet::no)
           .modified;
}

/// Collect the parts of an object that a function call may have written.
///
/// A struct that is tracked field by field, and is not top at the end of the
/// callee, is split into its fields, recursively. Any other value (a scalar,
/// a pointer, an array, a union, or a struct that is top or not tracked field
/// by field) is a single part, which is added to \p modified_paths if
/// may_have_been_written() holds for it.
/// \param path: The object, e.g., a symbol or a member expression
/// \param function_start: The state at the start of the callee
/// \param function_end: The state at the end of the callee
/// \param is_callee_location: Holds for every instruction that the call may
///   execute
/// \param ns: The namespace
/// \param [out] modified_paths: The access paths of the parts that the call
///   may have written, each with its value in \p function_end, are appended
///   to this
/// \return True if every part was added to \p modified_paths
static bool collect_modified_paths(
  const exprt &path,
  const abstract_environmentt &function_start,
  const abstract_environmentt &function_end,
  const std::function<bool(goto_programt::const_targett)> &is_callee_location,
  const namespacet &ns,
  std::vector<std::pair<exprt, abstract_object_pointert>> &modified_paths)
{
  abstract_object_pointert end_value = function_end.eval(path, ns);
  const typet &type = path.type();

  if(
    (type.id() == ID_struct || type.id() == ID_struct_tag) &&
    !end_value->is_top() &&
    std::dynamic_pointer_cast<const full_struct_abstract_objectt>(
      end_value->unwrap_context()))
  {
    const struct_typet &struct_type =
      type.id() == ID_struct ? to_struct_type(type)
                             : ns.follow_tag(to_struct_tag_type(type));
    bool all_written = true;
    for(const auto &component : struct_type.components())
    {
      if(!collect_modified_paths(
           member_exprt{path, component.get_name(), component.type()},
           function_start,
           function_end,
           is_callee_location,
           ns,
           modified_paths))
      {
        all_written = false;
      }
    }
    return all_written;
  }

  if(!may_have_been_written(
       function_start.eval(path, ns), end_value, is_callee_location))
  {
    return false;
  }

  modified_paths.emplace_back(path, std::move(end_value));
  return true;
}

void variable_sensitivity_domaint::merge_three_way_function_return(
  const ai_domain_baset &function_start,
  const ai_domain_baset &function_end,
  const std::function<bool(locationt)> &is_callee_location,
  const namespacet &ns)
{
  const variable_sensitivity_domaint &cast_function_start =
    static_cast<const variable_sensitivity_domaint &>(function_start);

  const variable_sensitivity_domaint &cast_function_end =
    static_cast<const variable_sensitivity_domaint &>(function_end);

  const std::vector<irep_idt> &modified_symbol_names =
    abstract_environmentt::modified_symbols(
      cast_function_start.abstract_state, cast_function_end.abstract_state);

  for(const auto &symbol_name : modified_symbol_names)
  {
    const symbol_exprt symbol = ns.lookup(symbol_name).symbol_expr();

    // Struct fields that the call cannot have written keep their values from
    // the call site.
    std::vector<std::pair<exprt, abstract_object_pointert>> modified_paths;
    const bool all_written = collect_modified_paths(
      symbol,
      cast_function_start.abstract_state,
      cast_function_end.abstract_state,
      is_callee_location,
      ns,
      modified_paths);

    if(all_written)
    {
      // The call may have written all of the symbol, in particular if it is
      // not a struct tracked field by field: assign the whole symbol.
      abstract_state.assign(
        symbol, cast_function_end.abstract_state.eval(symbol, ns), ns);
    }
    else
    {
      // Only assign the parts that the call may have written. This may be
      // none of them, for example if the callee only reads a field in a
      // condition, which changes the write locations of the struct itself.
      for(const auto &path_and_value : modified_paths)
        abstract_state.assign(path_and_value.first, path_and_value.second, ns);
    }
  }

  return;
}

void variable_sensitivity_domaint::assume(exprt expr, namespacet ns)
{
  ai_simplify(expr, ns);
  abstract_state.assume(expr, ns);
}

#ifdef ENABLE_STATS
abstract_object_statisticst
variable_sensitivity_domaint::gather_statistics(const namespacet &ns) const
{
  return abstract_state.gather_statistics(ns);
}
#endif
