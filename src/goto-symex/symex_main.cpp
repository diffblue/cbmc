/*******************************************************************\

Module: Symbolic Execution

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Symbolic Execution

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/cprover_prefix.h>
#include <util/exception_utils.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/format.h>
#include <util/format_expr.h>
#include <util/fresh_symbol.h>
#include <util/invariant.h>
#include <util/magic.h>
#include <util/mathematical_expr.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/replace_symbol.h>
#include <util/std_expr.h>

#include <pointer-analysis/value_set_dereference.h>

#include "goto_symex.h"
#include "path_storage.h"

#include <memory>

symex_configt::symex_configt(const optionst &options)
  : max_depth(options.get_unsigned_int_option("depth")),
    doing_path_exploration(options.is_set("paths")),
    allow_pointer_unsoundness(
      options.get_bool_option("allow-pointer-unsoundness")),
    constant_propagation(options.get_bool_option("propagation")),
    self_loops_to_assumptions(
      options.get_bool_option("self-loops-to-assumptions")),
    simplify_opt(options.get_bool_option("simplify")),
    unwinding_assertions(options.get_bool_option("unwinding-assertions")),
    partial_loops(options.get_bool_option("partial-loops")),
    run_validation_checks(options.get_bool_option("validate-ssa-equation")),
    show_symex_steps(options.get_bool_option("show-goto-symex-steps")),
    show_points_to_sets(options.get_bool_option("show-points-to-sets")),
    max_field_sensitivity_array_size(
      options.is_set("no-array-field-sensitivity") ? 0
      : options.is_set("max-field-sensitivity-array-size")
        ? options.get_unsigned_int_option("max-field-sensitivity-array-size")
        : DEFAULT_MAX_FIELD_SENSITIVITY_ARRAY_SIZE),
    complexity_limits_active(
      options.get_signed_int_option("symex-complexity-limit") > 0),
    cache_dereferences{options.get_bool_option("symex-cache-dereferences")}
{
}

/// If 'to' is not an instruction in our currently top-most active loop,
/// pop and re-check until we find an loop we're still active in, or empty
/// the stack.
static void pop_exited_loops(
  const goto_programt::const_targett &to,
  std::vector<framet::active_loop_infot> &active_loops)
{
  while(!active_loops.empty())
  {
    if(!active_loops.back().loop.contains(to))
      active_loops.pop_back();
    else
      break;
  }
}

void symex_transition(
  goto_symext::statet &state,
  goto_programt::const_targett to,
  bool is_backwards_goto)
{
  if(!state.call_stack().empty())
  {
    // initialize the loop counter of any loop we are newly entering
    // upon this transition; we are entering a loop if
    // 1. the transition from state.source.pc to "to" is not a backwards goto
    // or
    // 2. we are arriving from an outer loop

    // TODO: This should all be replaced by natural loop analysis.
    // This is because the way we detect loops is pretty imprecise.

    framet &frame = state.call_stack().top();
    const goto_programt::instructiont &instruction = *to;
    for(const auto &i_e : instruction.incoming_edges)
    {
      if(
        i_e->is_backwards_goto() && i_e->get_target() == to &&
        (!is_backwards_goto ||
         state.source.pc->location_number > i_e->location_number))
      {
        const auto loop_id =
          goto_programt::loop_id(state.source.function_id, *i_e);
        auto &current_loop_info = frame.loop_iterations[loop_id];
        current_loop_info.count = 0;

        // We've found a loop, put it on the stack and say it's our current
        // active loop.
        if(
          frame.loops_info && frame.loops_info->loop_map.find(to) !=
                                frame.loops_info->loop_map.end())
        {
          frame.active_loops.emplace_back(frame.loops_info->loop_map[to]);
        }
      }
    }

    // Only do this if we have active loop analysis going.
    if(!frame.active_loops.empty())
    {
      // Otherwise if we find we're transitioning out of a loop, make sure
      // to remove any loops we're not currently iterating over.

      // Match the do-while pattern.
      if(
        state.source.pc->is_backwards_goto() &&
        state.source.pc->location_number < to->location_number)
      {
        pop_exited_loops(to, frame.active_loops);
      }

      // Match for-each or while.
      for(const auto &incoming_edge : state.source.pc->incoming_edges)
      {
        if(
          incoming_edge->is_backwards_goto() &&
          incoming_edge->location_number < to->location_number)
        {
          pop_exited_loops(to, frame.active_loops);
        }
      }
    }
  }

  state.source.pc = to;
}

void symex_transition(goto_symext::statet &state)
{
  goto_programt::const_targett next = state.source.pc;
  ++next;
  symex_transition(state, next, false);
}

void goto_symext::symex_assert(
  const goto_programt::instructiont &instruction,
  statet &state)
{
  exprt condition = clean_expr(instruction.condition(), state, false);

  // First, push negations in and perhaps convert existential quantifiers into
  // universals:
  if(has_subexpr(condition, ID_exists) || has_subexpr(condition, ID_forall))
    do_simplify(condition, state.value_set);

  // Second, L2-rename universal quantifiers:
  if(has_subexpr(condition, ID_forall))
    rewrite_quantifiers(condition, state);

  // now rename, enables propagation
  exprt l2_condition = state.rename(std::move(condition), ns).get();

  // now try simplifier on it
  do_simplify(l2_condition, state.value_set);

  std::string msg = id2string(instruction.source_location().get_comment());
  if(msg.empty())
    msg = "assertion";

  vcc(
    l2_condition, instruction.source_location().get_property_id(), msg, state);
}

void goto_symext::vcc(
  const exprt &condition,
  const irep_idt &property_id,
  const std::string &msg,
  statet &state)
{
  state.total_vccs++;
  path_segment_vccs++;

  if(condition == true)
    return;

  const exprt guarded_condition = state.guard.guard_expr(condition);

  state.remaining_vccs++;
  target.assertion(
    state.guard.as_expr(), guarded_condition, property_id, msg, state.source);
}

/// Collect the top-level `r_ok`/`w_ok` conjuncts of \p cond, i.e. those that
/// must hold for the assumption to hold. `&&` chains are flattened; we do not
/// descend into negations, disjunctions or other operators, so an rw_ok that
/// only holds conditionally is not collected.
static void collect_top_level_rw_ok(
  const exprt &cond,
  std::vector<const prophecy_r_or_w_ok_exprt *> &rw_oks)
{
  if(cond.id() == ID_and)
  {
    for(const exprt &op : cond.operands())
      collect_top_level_rw_ok(op, rw_oks);
  }
  else if(
    const auto rw_ok = expr_try_dynamic_cast<prophecy_r_or_w_ok_exprt>(cond))
  {
    rw_oks.push_back(rw_ok);
  }
}

void goto_symext::try_create_rw_ok_backing_object(
  const prophecy_r_or_w_ok_exprt &rw_ok,
  statet &state)
{
  const exprt &ptr = rw_ok.pointer();
  if(ptr.id() != ID_symbol)
    return;

  // Only create backing objects for nondet/uninitialized pointers. If the
  // pointer already has a concrete value (e.g. a cast from an integer
  // constant), the rw_ok assumption will constrain the path naturally.
  exprt renamed_ptr = state.rename(ptr, ns).get();
  do_simplify(renamed_ptr, state.value_set);
  if(!is_ssa_expr(renamed_ptr))
    return;

  const auto &ptr_type = to_pointer_type(ptr.type());
  const typet &base_type = ptr_type.base_type();
  if(base_type.id() == ID_empty || base_type.id() == ID_code)
    return;

  auto elem_size = pointer_offset_size(base_type, ns);
  if(!elem_size.has_value() || *elem_size <= 0)
    return;

  // Rename and simplify the size to resolve variables.
  exprt size = state.rename(rw_ok.size(), ns).get();
  do_simplify(size, state.value_set);

  auto alloc_size = numeric_cast<mp_integer>(size);
  if(!alloc_size.has_value())
    return;

  if(*alloc_size < *elem_size)
  {
    // The assumed size is smaller than a single element, so we cannot create a
    // typed backing object. Rather than silently dropping the assumption, warn
    // the user: subsequent dereferences will still fail pointer checks as if no
    // rw_ok had been written.
    log.warning() << CPROVER_PREFIX "rw_ok assumption on '"
                  << to_symbol_expr(ptr).get_identifier() << "' has size "
                  << *alloc_size << " smaller than one element of size "
                  << *elem_size
                  << "; no backing object created and the assumption has no "
                     "effect"
                  << messaget::eom;
    return;
  }

  // Record the failed symbol for this pointer so that trigger_auto_object can
  // initialize its pointer members when the failed symbol is first
  // dereferenced.
  const auto &ptr_symbol = ns.lookup(to_symbol_expr(ptr).get_identifier());
  const irep_idt &failed_id = ptr_symbol.type.get(ID_C_failed_symbol);
  if(!failed_id.empty())
    state.rw_ok_failed_symbols.insert(failed_id);

  // Create a concrete backing object (an array for multi-element sizes).
  typet obj_type = base_type;
  if(*alloc_size > *elem_size)
  {
    mp_integer n_elements = (*alloc_size + *elem_size - 1) / *elem_size;
    obj_type = array_typet(base_type, from_integer(n_elements, size.type()));
  }

  symbolt &obj_symbol = get_fresh_aux_symbol(
    obj_type,
    "symex",
    "rw_ok_object",
    state.source.pc->source_location(),
    ID_C,
    state.symbol_table);
  obj_symbol.is_thread_local = false;
  obj_symbol.is_file_local = false;

  exprt obj_addr =
    obj_type.id() == ID_array
      ? address_of_exprt(
          index_exprt(
            obj_symbol.symbol_expr(), from_integer(0, c_index_type())),
          ptr_type)
      : address_of_exprt(obj_symbol.symbol_expr(), ptr_type);

  // For multi-element sizes, strongly assign the pointer so that array writes
  // and whole-array operations (e.g. __CPROVER_array_copy / array_equal)
  // resolve to a single concrete target. For single-element sizes, use an
  // assumption instead, which preserves pre-existing aliases (e.g. `b = a;`
  // ahead of `assume(rw_ok(a, sizeof(*a)))`). This asymmetry is a known
  // limitation, documented in doc/cprover-manual/memory-primitives.md.
  if(*alloc_size > *elem_size)
  {
    symex_assign(state, ptr, obj_addr);
  }
  else
  {
    state.value_set.assign(renamed_ptr, obj_addr, ns, false, true);
    symex_assume_l2(state, equal_exprt(state.rename(ptr, ns).get(), obj_addr));
  }
}

void goto_symext::symex_assume(statet &state, const exprt &cond)
{
  // When an assumption contains prophecy_rw_ok(ptr, size) with a compile-time
  // constant size, create a concrete backing object for ptr (see
  // \ref try_create_rw_ok_backing_object). We only act on rw_ok expressions
  // that are top-level conjuncts of the assumption: an rw_ok nested inside a
  // negation, disjunction or conditional must not unconditionally create the
  // object and constrain the pointer, as that would silently make e.g.
  // `!rw_ok(p, ...)` unsatisfiable or knock out the other operands of a
  // disjunction such as `p == &g || rw_ok(p, ...)`.
  // This must happen before renaming cond below, because the helper may emit a
  // symex_assume_l2 that advances SSA indices for the pointer variable.
  std::vector<const prophecy_r_or_w_ok_exprt *> top_level_rw_oks;
  collect_top_level_rw_ok(cond, top_level_rw_oks);
  for(const auto *rw_ok : top_level_rw_oks)
    try_create_rw_ok_backing_object(*rw_ok, state);

  exprt simplified_cond = clean_expr(cond, state, false);
  simplified_cond = state.rename(std::move(simplified_cond), ns).get();
  do_simplify(simplified_cond, state.value_set);

  // It would be better to call try_filter_value_sets after apply_condition,
  // but it is not currently possible. See the comment at the beginning of
  // \ref apply_goto_condition for more information.

  try_filter_value_sets(
    state, cond, state.value_set, &state.value_set, nullptr, ns);

  // apply_condition must come after rename because it might change the
  // constant propagator and the value-set and we read from those in rename
  state.apply_condition(simplified_cond, state, ns);

  symex_assume_l2(state, simplified_cond);
}

void goto_symext::symex_assume_l2(statet &state, const exprt &cond)
{
  if(cond == true)
    return;

  if(cond == false)
    state.reachable = false;

  // we are willing to re-write some quantified expressions
  exprt rewritten_cond = cond;
  if(has_subexpr(rewritten_cond, ID_exists))
    rewrite_quantifiers(rewritten_cond, state);

  if(state.threads.size() == 1)
  {
    exprt tmp = state.guard.guard_expr(rewritten_cond);
    target.assumption(state.guard.as_expr(), tmp, state.source);
  }
  // symex_target_equationt::convert_assertions would fail to
  // consider assumptions of threads that have a thread-id above that
  // of the thread containing the assertion:
  // T0                     T1
  // x=0;                   assume(x==1);
  // assert(x!=42);         x=42;
  else
    state.guard.add(rewritten_cond);

  if(state.atomic_section_id != 0 && state.guard.is_false())
    symex_atomic_end(state);
}

void goto_symext::rewrite_quantifiers(exprt &expr, statet &state)
{
  const bool is_assert = state.source.pc->is_assert();

  if(
    (is_assert && expr.id() == ID_forall) ||
    (!is_assert && expr.id() == ID_exists))
  {
    // for assertions e can rewrite "forall X. P" to "P", and
    // for assumptions we can rewrite "exists X. P" to "P"
    // we keep the quantified variable unique by means of L2 renaming
    auto &quant_expr = to_quantifier_expr(expr);
    symbol_exprt tmp0 =
      to_symbol_expr(to_ssa_expr(quant_expr.symbol()).get_original_expr());
    symex_decl(state, tmp0);
    instruction_local_symbols.push_back(tmp0);
    exprt tmp = quant_expr.where();
    rewrite_quantifiers(tmp, state);
    quant_expr.swap(tmp);
  }
  else if(expr.id() == ID_or || expr.id() == ID_and)
  {
    for(auto &op : expr.operands())
      rewrite_quantifiers(op, state);
  }
}

static void
switch_to_thread(goto_symex_statet &state, const unsigned int thread_nb)
{
  PRECONDITION(state.source.thread_nr < state.threads.size());
  PRECONDITION(thread_nb < state.threads.size());

  // save PC
  state.threads[state.source.thread_nr].pc = state.source.pc;
  state.threads[state.source.thread_nr].atomic_section_id =
    state.atomic_section_id;

  // get new PC
  state.source.thread_nr = thread_nb;
  state.source.pc = state.threads[thread_nb].pc;
  state.source.function_id = state.threads[thread_nb].function_id;

  state.guard = state.threads[thread_nb].guard;
  // A thread's initial state is certainly reachable:
  state.reachable = true;
}

void goto_symext::symex_threaded_step(
  statet &state,
  const get_goto_functiont &get_goto_function)
{
  symex_step(get_goto_function, state);

  _total_vccs = state.total_vccs;
  _remaining_vccs = state.remaining_vccs;

  if(should_pause_symex)
    return;

  // is there another thread to execute?
  if(
    state.call_stack().empty() &&
    state.source.thread_nr + 1 < state.threads.size())
  {
    unsigned t = state.source.thread_nr + 1;
#if 0
    std::cout << "********* Now executing thread " << t << '\n';
#endif
    switch_to_thread(state, t);
    symex_transition(state, state.source.pc, false);
  }
}

symbol_tablet goto_symext::symex_with_state(
  statet &state,
  const get_goto_functiont &get_goto_function)
{
  // resets the namespace to only wrap a single symbol table, and does so upon
  // destruction of an object of this type; instantiating the type is thus all
  // that's needed to achieve a reset upon exiting this method
  struct reset_namespacet
  {
    explicit reset_namespacet(namespacet &ns) : ns(ns)
    {
    }

    ~reset_namespacet()
    {
      // Get symbol table 1, the outer symbol table from the GOTO program
      const symbol_table_baset &st = ns.get_symbol_table();
      // Move a new namespace containing this symbol table over the top of the
      // current one
      ns = namespacet(st);
    }

    namespacet &ns;
  };

  // We'll be using ns during symbolic execution and it needs to know
  // about the names minted in `state`, so make it point both to
  // `state`'s symbol table and the symbol table of the original
  // goto-program.
  ns = namespacet(outer_symbol_table, state.symbol_table);

  // whichever way we exit this method, reset the namespace back to a sane state
  // as state.symbol_table might go out of scope
  reset_namespacet reset_ns(ns);

  PRECONDITION(state.call_stack().top().end_of_function->is_end_function());

  symex_threaded_step(state, get_goto_function);
  if(should_pause_symex)
    return state.symbol_table;

  while(!state.call_stack().empty())
  {
    state.has_saved_jump_target = false;
    state.has_saved_next_instruction = false;
    symex_threaded_step(state, get_goto_function);
    if(should_pause_symex)
      return state.symbol_table;
  }

  // Clients may need to construct a namespace with both the names in
  // the original goto-program and the names generated during symbolic
  // execution, so return the names generated through symbolic execution
  return state.symbol_table;
}

symbol_tablet goto_symext::resume_symex_from_saved_state(
  const get_goto_functiont &get_goto_function,
  const statet &saved_state,
  symex_target_equationt *const saved_equation)
{
  // saved_state contains a pointer to a symex_target_equationt that is
  // almost certainly stale. This is because equations are owned by bmcts,
  // and we construct a new bmct for every path that we execute. We're on a
  // new path now, so the old bmct and the equation that it owned have now
  // been deallocated. So, construct a new state from the old one, and make
  // its equation member point to the (valid) equation passed as an argument.
  statet state(saved_state, saved_equation);

  // Do NOT do the same initialization that `symex_with_state` does for a
  // fresh state, as that would clobber the saved state's program counter
  return symex_with_state(state, get_goto_function);
}

std::unique_ptr<goto_symext::statet> goto_symext::initialize_entry_point_state(
  const get_goto_functiont &get_goto_function)
{
  const irep_idt entry_point_id = goto_functionst::entry_point();

  const goto_functionst::goto_functiont *start_function;
  try
  {
    start_function = &get_goto_function(entry_point_id);
  }
  catch(const std::out_of_range &)
  {
    throw unsupported_operation_exceptiont("the program has no entry point");
  }

  // Get our path_storage pointer because this state will live beyond
  // this instance of goto_symext, so we can't take the reference directly.
  auto *storage = &path_storage;

  // create and prepare the state
  auto state = std::make_unique<statet>(
    symex_targett::sourcet(entry_point_id, start_function->body),
    symex_config.max_field_sensitivity_array_size,
    symex_config.simplify_opt,
    language_mode,
    guard_manager,
    [storage](const irep_idt &id) { return storage->get_unique_l2_index(id); });

  CHECK_RETURN(!state->threads.empty());
  CHECK_RETURN(!state->call_stack().empty());

  goto_programt::const_targett limit =
    std::prev(start_function->body.instructions.end());
  state->call_stack().top().end_of_function = limit;
  state->call_stack().top().calling_location.pc =
    state->call_stack().top().end_of_function;
  state->call_stack().top().hidden_function = start_function->is_hidden();
  // There is no function-call event for the entry point, so its
  // function-return event just uses the entry point's own hidden flag.
  state->call_stack().top().hidden_function_call = start_function->is_hidden();

  state->symex_target = &target;

  state->run_validation_checks = symex_config.run_validation_checks;

  // initialize support analyses
  auto emplace_safe_pointers_result =
    path_storage.safe_pointers.emplace(entry_point_id, local_safe_pointerst{});
  if(emplace_safe_pointers_result.second)
    emplace_safe_pointers_result.first->second(start_function->body);

  path_storage.dirty.populate_dirty_for_function(
    entry_point_id, *start_function);
  state->dirty = &path_storage.dirty;

  // Only enable loop analysis when complexity is enabled.
  if(symex_config.complexity_limits_active)
  {
    // Set initial loop analysis.
    path_storage.add_function_loops(entry_point_id, start_function->body);
    state->call_stack().top().loops_info =
      path_storage.get_loop_analysis(entry_point_id);
  }

  // make the first step onto the instruction pointed to by the initial program
  // counter
  symex_transition(*state, state->source.pc, false);

  return state;
}

symbol_tablet goto_symext::symex_from_entry_point_of(
  const get_goto_functiont &get_goto_function,
  const shadow_memory_field_definitionst &fields)
{
  auto state = initialize_entry_point_state(get_goto_function);
  // Initialize declared shadow memory fields
  state->shadow_memory.fields = fields;

  return symex_with_state(*state, get_goto_function);
}

void goto_symext::initialize_path_storage_from_entry_point_of(
  const get_goto_functiont &get_goto_function,
  symbol_table_baset &new_symbol_table,
  const shadow_memory_field_definitionst &fields)
{
  auto state = initialize_entry_point_state(get_goto_function);
  // Initialize declared shadow memory fields
  state->shadow_memory.fields = fields;

  path_storaget::patht entry_point_start(target, *state);
  entry_point_start.state.saved_target = state->source.pc;
  entry_point_start.state.has_saved_next_instruction = true;

  path_storage.push(entry_point_start);
}

goto_symext::get_goto_functiont
goto_symext::get_goto_function(abstract_goto_modelt &goto_model)
{
  return
    [&goto_model](const irep_idt &id) -> const goto_functionst::goto_functiont &
  { return goto_model.get_goto_function(id); };
}

messaget::mstreamt &
goto_symext::print_callstack_entry(const symex_targett::sourcet &source)
{
  log.status() << source.function_id
               << " location number: " << source.pc->location_number;

  return log.status();
}

void goto_symext::print_symex_step(statet &state)
{
  // If we're showing the route, begin outputting debug info, and don't print
  // instructions we don't run.

  // We also skip dead instructions as they don't add much to step-based
  // debugging and if there's no code block at this point.
  if(
    !symex_config.show_symex_steps || !state.reachable ||
    state.source.pc->type() == DEAD ||
    (state.source.pc->code().is_nil() &&
     state.source.pc->type() != END_FUNCTION))
  {
    return;
  }

  if(state.source.pc->code().is_not_nil())
  {
    auto guard_expression = state.guard.as_expr();
    std::size_t size = 0;
    for(auto it = guard_expression.depth_begin();
        it != guard_expression.depth_end();
        ++it)
    {
      size++;
    }

    log.status() << "[Guard size: " << size << "] "
                 << format(state.source.pc->code());

    if(
      state.source.pc->source_location().is_not_nil() &&
      !state.source.pc->source_location().get_java_bytecode_index().empty())
    {
      log.status()
        << " bytecode index: "
        << state.source.pc->source_location().get_java_bytecode_index();
    }

    log.status() << messaget::eom;
  }

  // Print the method we're returning too.
  const auto &call_stack = state.threads[state.source.thread_nr].call_stack;
  if(state.source.pc->type() == END_FUNCTION)
  {
    log.status() << messaget::eom;

    if(!call_stack.empty())
    {
      log.status() << "Returning to: ";
      print_callstack_entry(call_stack.back().calling_location)
        << messaget::eom;
    }

    log.status() << messaget::eom;
  }

  // On a function call print the entire call stack.
  if(state.source.pc->type() == FUNCTION_CALL)
  {
    log.status() << messaget::eom;

    if(!call_stack.empty())
    {
      log.status() << "Call stack:" << messaget::eom;

      for(auto &frame : call_stack)
      {
        print_callstack_entry(frame.calling_location) << messaget::eom;
      }

      print_callstack_entry(state.source) << messaget::eom;

      // Add the method we're about to enter with no location number.
      log.status() << format(state.source.pc->call_function()) << messaget::eom
                   << messaget::eom;
    }
  }
}

/// do just one step
void goto_symext::symex_step(
  const get_goto_functiont &get_goto_function,
  statet &state)
{
  // Print debug statements if they've been enabled.
  print_symex_step(state);
  execute_next_instruction(get_goto_function, state);
  kill_instruction_local_symbols(state);
}

void goto_symext::execute_next_instruction(
  const get_goto_functiont &get_goto_function,
  statet &state)
{
  PRECONDITION(!state.threads.empty());
  PRECONDITION(!state.call_stack().empty());

  const goto_programt::instructiont &instruction = *state.source.pc;

  if(!symex_config.doing_path_exploration)
    merge_gotos(state);

  // depth exceeded?
  if(state.depth > symex_config.max_depth)
  {
    // Rule out this path:
    symex_assume_l2(state, false_exprt());
  }
  state.depth++;

  // actually do instruction
  switch(instruction.type())
  {
  case SKIP:
    if(state.reachable)
      target.location(state.guard.as_expr(), state.source);
    symex_transition(state);
    break;

  case END_FUNCTION:
    // do even if !state.reachable to clear out frame created
    // in symex_start_thread
    symex_end_of_function(state);
    symex_transition(state);
    break;

  case LOCATION:
    if(state.reachable)
      target.location(state.guard.as_expr(), state.source);
    symex_transition(state);
    break;

  case GOTO:
    if(state.reachable)
      symex_goto(state);
    else
      symex_unreachable_goto(state);
    break;

  case ASSUME:
    if(state.reachable)
      symex_assume(state, instruction.condition());
    symex_transition(state);
    break;

  case ASSERT:
    if(state.reachable && !ignore_assertions)
      symex_assert(instruction, state);
    symex_transition(state);
    break;

  case SET_RETURN_VALUE:
    if(state.reachable)
      symex_set_return_value(state, instruction.return_value());
    symex_transition(state);
    break;

  case ASSIGN:
    if(state.reachable)
      symex_assign(state, instruction.assign_lhs(), instruction.assign_rhs());

    symex_transition(state);
    break;

  case FUNCTION_CALL:
    if(state.reachable)
      symex_function_call(get_goto_function, state, instruction);
    else
      symex_transition(state);
    break;

  case OTHER:
    if(state.reachable)
      symex_other(state);
    symex_transition(state);
    break;

  case DECL:
    if(state.reachable)
      symex_decl(state);
    symex_transition(state);
    break;

  case DEAD:
    symex_dead(state);
    symex_transition(state);
    break;

  case START_THREAD:
    symex_start_thread(state);
    symex_transition(state);
    break;

  case END_THREAD:
    // behaves like assume(0);
    if(state.reachable)
      state.reachable = false;
    symex_transition(state);
    break;

  case ATOMIC_BEGIN:
    symex_atomic_begin(state);
    symex_transition(state);
    break;

  case ATOMIC_END:
    symex_atomic_end(state);
    symex_transition(state);
    break;

  case CATCH:
    symex_catch(state);
    symex_transition(state);
    break;

  case THROW:
    symex_throw(state);
    symex_transition(state);
    break;

  case NO_INSTRUCTION_TYPE:
    throw unsupported_operation_exceptiont("symex got NO_INSTRUCTION");

  case INCOMPLETE_GOTO:
    DATA_INVARIANT(false, "symex got unexpected instruction type");
  }

  complexity_violationt complexity_result =
    complexity_module.check_complexity(state);
  if(complexity_result != complexity_violationt::NONE)
    complexity_module.run_transformations(complexity_result, state);
}

void goto_symext::kill_instruction_local_symbols(statet &state)
{
  for(const auto &symbol_expr : instruction_local_symbols)
    symex_dead(state, symbol_expr);
  instruction_local_symbols.clear();
}

/// Check if an expression only contains one unique symbol (possibly repeated
/// multiple times)
/// \param expr: The expression to examine
/// \return If only one unique symbol occurs in \p expr then return it;
///   otherwise return an empty std::optional
static std::optional<symbol_exprt>
find_unique_pointer_typed_symbol(const exprt &expr)
{
  std::optional<symbol_exprt> return_value;
  for(auto &node : pre_traversal(expr))
  {
    const symbol_exprt *symbol_expr = expr_try_dynamic_cast<symbol_exprt>(node);
    if(symbol_expr && can_cast_type<pointer_typet>(symbol_expr->type()))
    {
      // If we already have a potential return value, check if it is the same
      // symbol, and return an empty std::optional if not
      if(return_value && *symbol_expr != *return_value)
      {
        return {};
      }
      return_value = *symbol_expr;
    }
  }

  // Either expr contains no pointer-typed symbols or it contains one unique
  // pointer-typed symbol, possibly repeated multiple times
  return return_value;
}

void goto_symext::try_filter_value_sets(
  goto_symex_statet &state,
  exprt condition,
  const value_sett &original_value_set,
  value_sett *jump_taken_value_set,
  value_sett *jump_not_taken_value_set,
  const namespacet &ns)
{
  condition = state.rename<L1>(std::move(condition), ns).get();

  std::optional<symbol_exprt> symbol_expr =
    find_unique_pointer_typed_symbol(condition);

  if(!symbol_expr)
  {
    return;
  }

  const pointer_typet &symbol_type = to_pointer_type(symbol_expr->type());

  const std::vector<exprt> value_set_elements =
    original_value_set.get_value_set(*symbol_expr, ns);

  std::unordered_set<exprt, irep_hash> erase_from_jump_taken_value_set;
  std::unordered_set<exprt, irep_hash> erase_from_jump_not_taken_value_set;
  erase_from_jump_taken_value_set.reserve(value_set_elements.size());
  erase_from_jump_not_taken_value_set.reserve(value_set_elements.size());

  // Try evaluating the condition with the symbol replaced by a pointer to each
  // one of its possible values in turn. If that leads to a true for some
  // value_set_element then we can delete it from the value set that will be
  // used if the condition is false, and vice versa.
  for(const exprt &value_set_element : value_set_elements)
  {
    if(
      value_set_element.id() == ID_unknown ||
      value_set_element.id() == ID_invalid)
    {
      continue;
    }

    const bool exclude_null_derefs = false;
    if(value_set_dereferencet::should_ignore_value(
         value_set_element, exclude_null_derefs, language_mode))
    {
      continue;
    }

    value_set_dereferencet::valuet value =
      value_set_dereferencet::build_reference_to(
        value_set_element, *symbol_expr, ns);

    if(value.pointer.is_nil())
      continue;

    exprt modified_condition(condition);

    address_of_aware_replace_symbolt replace_symbol{};
    replace_symbol.insert(*symbol_expr, value.pointer);
    replace_symbol(modified_condition);

    // This do_simplify() is needed for the following reason: if `condition` is
    // `*p == a` and we replace `p` with `&a` then we get `*&a == a`. Suppose
    // our constant propagation knows that `a` is `1`. Without this call to
    // do_simplify(), state.rename() turns this into `*&a == 1` (because
    // rename() doesn't do constant propagation inside addresses), which
    // do_simplify() turns into `a == 1`, which cannot be evaluated as true
    // without another round of constant propagation.
    // It would be sufficient to replace this call to do_simplify() with
    // something that just replaces `*&x` with `x` whenever it finds it.
    do_simplify(modified_condition, state.value_set);

    state.record_events.push(false);
    modified_condition = state.rename(std::move(modified_condition), ns).get();
    state.record_events.pop();

    do_simplify(modified_condition, state.value_set);

    if(jump_taken_value_set && modified_condition == false)
    {
      erase_from_jump_taken_value_set.insert(value_set_element);
    }
    else if(jump_not_taken_value_set && modified_condition == true)
    {
      erase_from_jump_not_taken_value_set.insert(value_set_element);
    }
  }
  if(jump_taken_value_set && !erase_from_jump_taken_value_set.empty())
  {
    auto entry_index = jump_taken_value_set->get_index_of_symbol(
      symbol_expr->identifier(), symbol_type, "", ns);
    jump_taken_value_set->erase_values_from_entry(
      *entry_index, erase_from_jump_taken_value_set);
  }
  if(jump_not_taken_value_set && !erase_from_jump_not_taken_value_set.empty())
  {
    auto entry_index = jump_not_taken_value_set->get_index_of_symbol(
      symbol_expr->identifier(), symbol_type, "", ns);
    jump_not_taken_value_set->erase_values_from_entry(
      *entry_index, erase_from_jump_not_taken_value_set);
  }
}
