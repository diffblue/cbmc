/*******************************************************************\

Module: Over-approximating uncaught exceptions analysis

Author: Cristina David

\*******************************************************************/

/// \file
/// Over-approximating uncaught exceptions analysis

#ifdef DEBUG
#include <iostream>
#endif
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>
#include <util/symbol.h>

#include <goto-programs/goto_functions.h>

#include "uncaught_exceptions_analysis.h"

/// Returns the compile type of an exception
irep_idt
uncaught_exceptions_domaint::get_exception_type(const pointer_typet &type)
{
  if(type.base_type().id() == ID_struct_tag)
    return to_struct_tag_type(type.base_type()).get_identifier();
  else
    return ID_empty;
}

/// Returns the symbol corresponding to an exception
exprt uncaught_exceptions_domaint::get_exception_symbol(const exprt &expr)
{
  if(expr.id() != ID_symbol && expr.operands().size() >= 1)
    return get_exception_symbol(to_multi_ary_expr(expr).op0());

  return expr;
}

/// The join operator for the uncaught exceptions domain
void uncaught_exceptions_domaint::join(
  const irep_idt &element)
{
  thrown.insert(element);
}

void uncaught_exceptions_domaint::join(
  const std::set<irep_idt> &elements)
{
  thrown.insert(elements.begin(), elements.end());
}

void uncaught_exceptions_domaint::join(
  const std::vector<irep_idt> &elements)
{
  thrown.insert(elements.begin(), elements.end());
}


/// The transformer for the uncaught exceptions domain
void uncaught_exceptions_domaint::transform(
  const goto_programt::const_targett from,
  uncaught_exceptions_analysist &uea,
  const namespacet &)
{
  transform_java(from, uea);
}

const irep_idt &uncaught_exceptions_domaint::unknown_java_exception()
{
  static const irep_idt unknown{"@unknown-java-exception"};
  return unknown;
}

std::set<irep_idt>
uncaught_exceptions_domaint::java_exceptions_of(const exprt &expr) const
{
  if(expr.id() == ID_typecast)
    return java_exceptions_of(to_typecast_expr(expr).op());

  if(expr.id() == ID_symbol)
  {
    const auto found = java_values.find(to_symbol_expr(expr).identifier());
    if(found != java_values.end())
      return found->second;
  }
  else if(expr.is_constant() && to_constant_expr(expr).is_null_pointer())
  {
    // the exception lowering's dispatch of a null in-flight exception
    // matches no handler and leaves no exception in flight
    return {};
  }
  else if(
    expr.id() == ID_side_effect &&
    (to_side_effect_expr(expr).get_statement() == ID_java_new ||
     to_side_effect_expr(expr).get_statement() == ID_allocate) &&
    expr.type().id() == ID_pointer &&
    to_pointer_type(expr.type()).base_type().id() == ID_struct_tag)
  {
    // a new object, whose class is the type it is allocated with (also once
    // remove_java_new has lowered the allocation, which then sets the class
    // identifier of the object to that type)
    return {to_struct_tag_type(to_pointer_type(expr.type()).base_type())
              .get_identifier()};
  }

  return {unknown_java_exception()};
}

bool uncaught_exceptions_domaint::java_handler_catches(
  const irep_idt &tag,
  const irep_idt &exception,
  const uncaught_exceptions_analysist &uea)
{
  if(tag.empty())
    return true;
  if(exception == unknown_java_exception())
    return false;

  // remove_instanceof: the class identifier of the object is the handler's
  // class or one of its subclasses in the class hierarchy
  auto entry = java_caught_classes.find(tag);
  if(entry == java_caught_classes.end())
  {
    const class_hierarchyt &hierarchy = uea.java_class_hierarchy != nullptr
                                          ? *uea.java_class_hierarchy
                                          : class_hierarchy;
    const std::vector<irep_idt> subclasses = hierarchy.get_children_trans(tag);
    std::set<irep_idt> classes;
    classes.insert(subclasses.begin(), subclasses.end());
    classes.insert(tag);
    entry = java_caught_classes.emplace(tag, std::move(classes)).first;
  }
  return entry->second.count(exception) != 0;
}

void uncaught_exceptions_domaint::java_dispatch(
  const std::set<irep_idt> &exceptions,
  const uncaught_exceptions_analysist &uea)
{
  for(const irep_idt &exception : exceptions)
  {
    bool caught = false;
    for(auto try_block = java_try_blocks.rbegin();
        !caught && try_block != java_try_blocks.rend();
        ++try_block)
    {
      for(const java_handlert &handler : *try_block)
      {
        caught = java_handler_catches(handler.tag, exception, uea);
        // an exception of unknown class may be caught by any handler
        if(caught || exception == unknown_java_exception())
          java_dispatched[handler.target].insert(exception);
        if(caught)
          break;
      }
    }
    if(!caught)
      join(exception);
  }
}

void uncaught_exceptions_domaint::transform_java(
  const goto_programt::const_targett from,
  uncaught_exceptions_analysist &uea)
{
  const goto_programt::instructiont &instruction = *from;

  switch(instruction.type())
  {
  case THROW:
    // the exception lowering makes this object the in-flight exception
    // (remove_exceptionst::instrument_throw)
    java_dispatch(
      java_exceptions_of(get_exception_symbol(instruction.code())), uea);
    break;
  case CATCH:
  {
    const irep_idt &statement = instruction.code().get_statement();
    if(statement == ID_push_catch)
    {
      const code_push_catcht::exception_listt &exception_list =
        to_code_push_catch(instruction.code()).exception_list();
      std::vector<java_handlert> handlers;
      for(const auto &target : instruction.targets)
      {
        if(handlers.size() == exception_list.size())
          break;
        handlers.push_back(
          java_handlert{exception_list[handlers.size()].get_tag(), &*target});
      }
      java_try_blocks.push_back(std::move(handlers));
    }
    else if(statement == ID_pop_catch && !java_try_blocks.empty())
      java_try_blocks.pop_back();
    break;
  }
  case FUNCTION_CALL:
  {
    // use the current information about the callee
    const exprt &function = instruction.call_function();
    if(function.id() == ID_symbol)
    {
      java_dispatch(
        uea.exceptions_map[to_symbol_expr(function).identifier()], uea);
    }
    else
      java_dispatch({unknown_java_exception()}, uea);
    break;
  }
  case DECL:
  case DEAD:
  case ASSIGN:
  case SET_RETURN_VALUE:
  case GOTO:
  case ATOMIC_BEGIN:
  case ATOMIC_END:
  case START_THREAD:
  case END_THREAD:
  case END_FUNCTION:
  case ASSERT:
  case ASSUME:
  case LOCATION:
  case SKIP:
  case OTHER:
    break;
  case INCOMPLETE_GOTO:
  case NO_INSTRUCTION_TYPE:
    DATA_INVARIANT(false, "Only complete instructions can be analyzed");
    break;
  }
}

/// How the local variables of a Java function get their values, and which
/// landing pads the dispatch of an exception to a handler reaches
struct uncaught_exceptions_domaint::java_function_infot
{
  /// The definitions of a local variable
  struct definitionst
  {
    /// the right-hand sides of the assignments to it
    std::vector<const exprt *> assigned;
    /// the landing pads that bind the in-flight exception to it
    std::vector<const goto_programt::instructiont *> landing_pads;
    /// whether it has a definition that the analysis does not follow, the
    /// return value of a call, for instance
    bool other = false;
  };

  /// the definitions of the local variables whose values the analysis
  /// follows (java_values)
  std::map<irep_idt, definitionst> definitions;

  /// for each landing pad, the handlers whose first instructions lead to it
  std::map<
    const goto_programt::instructiont *,
    std::vector<const goto_programt::instructiont *>>
    landing_pad_handlers;

  /// the handlers whose first instructions do not lead to a landing pad
  std::vector<const goto_programt::instructiont *> unbound_handlers;
};

/// Whether the analysis follows the values of \p expr: a local variable of
/// reference type, not a parameter (whose values come from the callers) nor
/// a variable with static lifetime (which other functions may assign)
static bool is_followed_java_local(const exprt &expr, const namespacet &ns)
{
  if(expr.id() != ID_symbol || expr.type().id() != ID_pointer)
    return false;
  const symbolt *symbol = nullptr;
  if(ns.lookup(to_symbol_expr(expr).identifier(), symbol))
    return false;
  return !symbol->is_static_lifetime && !symbol->is_parameter;
}

/// The landing pad that the dispatch of an exception to the handler that
/// starts at \p handler reaches: the goto conversion of a handler of the
/// bytecode emits declarations, then the landing pad
/// (java_bytecode_convert_methodt::convert_instructions).  None (end) if
/// other instructions come first.
static goto_programt::const_targett java_handler_landing_pad(
  goto_programt::const_targett handler,
  goto_programt::const_targett end)
{
  while(handler != end && (handler->is_decl() || handler->is_dead() ||
                           handler->is_skip() || handler->is_location()))
  {
    ++handler;
  }
  if(
    handler != end && handler->is_catch() &&
    handler->code().get_statement() == ID_exception_landingpad)
  {
    return handler;
  }
  return end;
}

uncaught_exceptions_domaint::java_function_infot
uncaught_exceptions_domaint::collect_java_function_info(
  const goto_programt &goto_program,
  const namespacet &ns)
{
  java_function_infot info;
  std::set<const goto_programt::instructiont *> handlers;

  forall_goto_program_instructions(it, goto_program)
  {
    if(it->is_assign() && is_followed_java_local(it->assign_lhs(), ns))
    {
      info.definitions[to_symbol_expr(it->assign_lhs()).identifier()]
        .assigned.push_back(&it->assign_rhs());
    }
    else if(
      it->is_function_call() && is_followed_java_local(it->call_lhs(), ns))
    {
      info.definitions[to_symbol_expr(it->call_lhs()).identifier()].other =
        true;
    }
    else if(
      it->is_catch() && it->code().get_statement() == ID_exception_landingpad &&
      is_followed_java_local(to_code_landingpad(it->code()).catch_expr(), ns))
    {
      info
        .definitions[to_symbol_expr(to_code_landingpad(it->code()).catch_expr())
                       .identifier()]
        .landing_pads.push_back(&*it);
    }
    else if(it->is_catch() && it->code().get_statement() == ID_push_catch)
    {
      for(const auto &target : it->targets)
      {
        if(!handlers.insert(&*target).second)
          continue;
        const goto_programt::const_targett landing_pad =
          java_handler_landing_pad(target, goto_program.instructions.end());
        if(landing_pad == goto_program.instructions.end())
          info.unbound_handlers.push_back(&*target);
        else
          info.landing_pad_handlers[&*landing_pad].push_back(&*target);
      }
    }
  }

  return info;
}

void uncaught_exceptions_domaint::java_update_values(
  const java_function_infot &info)
{
  java_values.clear();
  for(const auto &entry : info.definitions)
    java_values[entry.first];

  bool changed = true;
  while(changed)
  {
    changed = false;
    for(const auto &entry : info.definitions)
    {
      std::set<irep_idt> &values = java_values[entry.first];
      const std::size_t size = values.size();
      if(entry.second.other)
        values.insert(unknown_java_exception());
      for(const exprt *rhs : entry.second.assigned)
      {
        const std::set<irep_idt> exceptions = java_exceptions_of(*rhs);
        values.insert(exceptions.begin(), exceptions.end());
      }
      // a landing pad binds an exception dispatched to a handler that leads
      // to it, or to one that does not lead to a landing pad
      for(const auto *landing_pad : entry.second.landing_pads)
      {
        std::vector<const goto_programt::instructiont *> handlers =
          info.unbound_handlers;
        const auto found = info.landing_pad_handlers.find(landing_pad);
        if(found != info.landing_pad_handlers.end())
          handlers.insert(
            handlers.end(), found->second.begin(), found->second.end());
        for(const auto *handler : handlers)
        {
          const std::set<irep_idt> &dispatched = java_dispatched[handler];
          values.insert(dispatched.begin(), dispatched.end());
        }
      }
      if(values.size() != size)
        changed = true;
    }
  }
}

void uncaught_exceptions_domaint::transform_java_function(
  const goto_programt &goto_program,
  uncaught_exceptions_analysist &uea,
  const namespacet &ns)
{
  make_top();
  const java_function_infot info = collect_java_function_info(goto_program, ns);

  // the exceptions that the handlers catch determine those that rethrows
  // throw, which may be dispatched to handlers again: scan the function
  // until the exceptions dispatched to its handlers no longer change
  std::size_t dispatched_size = 0;
  while(true)
  {
    java_update_values(info);
    thrown.clear();
    java_try_blocks.clear();
    forall_goto_program_instructions(it, goto_program)
      transform_java(it, uea);

    // an exception dispatched to a handler that does not start with a
    // landing pad remains in flight
    for(const auto *handler : info.unbound_handlers)
      join(java_dispatched[handler]);

    std::size_t size = 0;
    for(const auto &entry : java_dispatched)
      size += entry.second.size();
    if(size == dispatched_size)
      break;
    dispatched_size = size;
  }
}

/// Returns the value of the private member thrown
const std::set<irep_idt> &uncaught_exceptions_domaint::get_elements() const
{
  return thrown;
}

/// Constructs the class hierarchy
void uncaught_exceptions_domaint::operator()(
  const namespacet &ns)
{
  class_hierarchy(ns.get_symbol_table());
}

uncaught_exceptions_analysist::uncaught_exceptions_analysist(
  const class_hierarchyt &class_hierarchy)
  : java_class_hierarchy(&class_hierarchy)
{
}

/// Runs the uncaught exceptions analysis, which  populates the exceptions map
void uncaught_exceptions_analysist::collect_uncaught_exceptions(
  const goto_functionst &goto_functions,
  const namespacet &ns)
{
  bool change=true;

  while(change)
  {
    change=false;
    // add all the functions to the worklist
    for(const auto &gf_entry : goto_functions.function_map)
    {
      domain.make_top();
      const goto_programt &goto_program = gf_entry.second.body;

      if(goto_program.empty())
        continue;

      domain.transform_java_function(goto_program, *this, ns);
      // did our estimation for the current function improve?
      const std::set<irep_idt> &elements=domain.get_elements();
      if(exceptions_map[gf_entry.first].size() < elements.size())
      {
        change=true;
        exceptions_map[gf_entry.first] = elements;
      }
    }
  }
}

/// Prints the exceptions map that maps each method to the  set of exceptions
/// that may escape it
void uncaught_exceptions_analysist::output(
  const goto_functionst &goto_functions) const
{
  (void)goto_functions; // unused parameter
#ifdef DEBUG
  for(const auto &gf_entry : goto_functions.function_map)
  {
    const auto fn = gf_entry.first;
    const exceptions_mapt::const_iterator found=exceptions_map.find(fn);
    // Functions like __CPROVER_assert and __CPROVER_assume are replaced by
    // explicit GOTO instructions and will not show up in exceptions_map.
    if(found==exceptions_map.end())
      continue;

    const auto &fs=found->second;
    if(!fs.empty())
    {
      std::cout << "Uncaught exceptions in function " <<
        fn << ": " << std::endl;
      for(const auto exc_id : fs)
        std::cout << id2string(exc_id) << " ";
      std::cout << std::endl;
    }
  }
#endif
}

/// Applies the uncaught exceptions analysis and  outputs the result
void uncaught_exceptions_analysist::operator()(
  const goto_functionst &goto_functions,
  const namespacet &ns,
  exceptions_mapt &exceptions)
{
  if(java_class_hierarchy == nullptr)
    domain(ns);
  collect_uncaught_exceptions(goto_functions, ns);
  exceptions=exceptions_map;
  output(goto_functions);
}

/// Applies the uncaught exceptions analysis and  outputs the result
void uncaught_exceptions(
  const goto_functionst &goto_functions,
  const namespacet &ns,
  std::map<irep_idt, std::set<irep_idt>> &exceptions_map)
{
  uncaught_exceptions_analysist exceptions;
  exceptions(goto_functions, ns, exceptions_map);
}

void uncaught_exceptions(
  const goto_functionst &goto_functions,
  const namespacet &ns,
  const class_hierarchyt &class_hierarchy,
  std::map<irep_idt, std::set<irep_idt>> &exceptions_map)
{
  uncaught_exceptions_analysist exceptions{class_hierarchy};
  exceptions(goto_functions, ns, exceptions_map);
}
