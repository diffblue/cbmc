/*******************************************************************\

Module: Dynamic frame condition checking

Author: Remi Delmas, delmasrd@amazon.com

\*******************************************************************/
#include "dfcc_infer_loop_assigns.h"

#include <util/find_symbols.h>
#include <util/pointer_expr.h>

#include <goto-programs/goto_inline.h>

#include <analyses/dirty.h>
#include <analyses/local_may_alias.h>
#include <goto-instrument/contracts/utils.h>

#include "dfcc_loop_nesting_graph.h"
#include "dfcc_root_object.h"
#include "dfcc_utils.h"
#include "dfcc_write_summaries.h"

#include <map>
#include <vector>

/// Builds a call expression `object_whole(expr)`
static exprt
make_object_whole_call_expr(const exprt &expr, const namespacet &ns)
{
  const symbolt &object_whole_sym = ns.lookup(CPROVER_PREFIX "object_whole");
  const code_typet &object_whole_code_type =
    to_code_type(object_whole_sym.type);
  return side_effect_expr_function_callt(
    object_whole_sym.symbol_expr(),
    {{expr}},
    object_whole_code_type.return_type(),
    expr.source_location());
}

/// Returns true iff \p expr contains at least one identifier found in
/// \p identifiers.
static bool
depends_on(const exprt &expr, std::unordered_set<irep_idt> identifiers)
{
  const std::unordered_set<irep_idt> ids = find_symbol_identifiers(expr);
  for(const auto &id : ids)
  {
    if(identifiers.find(id) != identifiers.end())
      return true;
  }
  return false;
}

/// Adds to \p gen the identifiers of \p candidates that \p instruction reads,
/// and to \p kill those whose whole value it overwrites (or whose lifetime it
/// starts or ends). A write to a part of a variable (e.g. `x.f = e`) does not
/// overwrite its whole value, so it counts as a read of it, which is
/// conservative for liveness. The candidates are not dirty, so no instruction
/// reads or writes them through a pointer.
static void gen_kill(
  const goto_programt::instructiont &instruction,
  const std::unordered_set<irep_idt> &candidates,
  std::unordered_set<irep_idt> &gen,
  std::unordered_set<irep_idt> &kill)
{
  const auto add_reads = [&](const exprt &expr)
  {
    for(const auto &id : find_symbol_identifiers(expr))
    {
      if(candidates.find(id) != candidates.end())
        gen.insert(id);
    }
  };
  const auto add_write = [&](const exprt &lhs)
  {
    if(lhs.id() == ID_symbol)
    {
      const auto &id = to_symbol_expr(lhs).get_identifier();
      if(candidates.find(id) != candidates.end())
        kill.insert(id);
    }
    else
      add_reads(lhs);
  };

  switch(instruction.type())
  {
  case ASSIGN:
    add_reads(instruction.assign_rhs());
    add_write(instruction.assign_lhs());
    break;
  case FUNCTION_CALL:
    add_reads(instruction.call_function());
    for(const auto &arg : instruction.call_arguments())
      add_reads(arg);
    add_write(instruction.call_lhs());
    break;
  case DECL:
    add_write(instruction.decl_symbol());
    break;
  case DEAD:
    add_write(instruction.dead_symbol());
    break;
  case GOTO:
  case ASSUME:
  case ASSERT:
    add_reads(instruction.condition());
    break;
  case SET_RETURN_VALUE:
    add_reads(instruction.return_value());
    break;
  case OTHER:
    for(const auto &op : instruction.code().operands())
      add_reads(op);
    break;
  case END_THREAD:
  case END_FUNCTION:
  case ATOMIC_BEGIN:
  case ATOMIC_END:
  case SKIP:
  case LOCATION:
  case CATCH:
  case THROW:
  case START_THREAD:
    break;
  case NO_INSTRUCTION_TYPE:
  case INCOMPLETE_GOTO:
    UNREACHABLE;
    break;
  }
}

/// Identifiers by instruction.
using instruction_idst = std::map<
  goto_programt::const_targett,
  std::unordered_set<irep_idt>,
  goto_programt::target_less_than>;

/// The identifiers that the contract clauses of the loops of \p body read,
/// recorded both at the head and at the latch of each loop. DFCC evaluates
/// the clauses of a loop (see dfcc_instrument_loopt) right before its head,
/// on entry to snapshot the invariant, the history variables and the assigns
/// clause targets, and in the step case to assume the invariant and to record
/// the decreases clause, and right before its latch, to check the invariant
/// and the decreases clause. The evaluation on entry is in the pre-head, which
/// is not in the loop, but it precedes the head immediately and is in every
/// other loop that contains the head. For the loop itself, both a read in the
/// pre-head (a use outside the loop) and a read at the head (which makes the
/// variable live there) prevent the variable from being a loop local.
/// Only the clauses in the program are recorded, since the loop locals are an
/// input of assigns clause inference. The targets of an inferred clause are the
/// left-hand sides of the assignments in the loop, whose reads gen_kill counts,
/// and their may-aliases, which only add to the write set of the loop.
static instruction_idst gen_clause_reads(const goto_programt &body)
{
  instruction_idst result;
  forall_goto_program_instructions(it, body)
  {
    if(!it->is_backwards_goto())
      continue;
    std::unordered_set<irep_idt> ids;
    for(const exprt &clause :
        {get_loop_assigns(it),
         get_loop_invariants(it, false),
         get_loop_decreases(it, false)})
    {
      const auto clause_ids = find_symbol_identifiers(clause);
      ids.insert(clause_ids.begin(), clause_ids.end());
    }
    if(ids.empty())
      continue;
    result[it].insert(ids.begin(), ids.end());
    result[it->get_target()].insert(ids.begin(), ids.end());
  }
  return result;
}

/// Adds to \p gen the identifiers of \p candidates that \p clause_reads
/// records for \p target. DFCC evaluates these clauses before \p target, so
/// they are read even if \p target overwrites them.
static void add_clause_reads(
  goto_programt::const_targett target,
  const instruction_idst &clause_reads,
  const std::unordered_set<irep_idt> &candidates,
  std::unordered_set<irep_idt> &gen)
{
  const auto entry = clause_reads.find(target);
  if(entry == clause_reads.end())
    return;
  for(const auto &id : entry->second)
  {
    if(candidates.find(id) != candidates.end())
      gen.insert(id);
  }
}

/// The identifiers of \p candidates that are live at \p target, i.e., that
/// may be read on some path from \p target before being overwritten as a
/// whole (see \ref gen_kill), where the loop contract clauses in
/// \p clause_reads count as reads (see \ref gen_clause_reads).
static std::unordered_set<irep_idt> live_at(
  const goto_programt &body,
  goto_programt::const_targett target,
  const std::unordered_set<irep_idt> &candidates,
  const instruction_idst &clause_reads)
{
  std::map<
    goto_programt::const_targett,
    std::unordered_set<irep_idt>,
    goto_programt::target_less_than>
    live;
  std::vector<goto_programt::const_targett> targets;
  forall_goto_program_instructions(it, body)
    targets.push_back(it);

  // Backward analysis to a fixpoint. The sets only grow, so comparing their
  // sizes detects changes.
  bool changed = true;
  while(changed)
  {
    changed = false;
    for(auto t_it = targets.rbegin(); t_it != targets.rend(); ++t_it)
    {
      std::unordered_set<irep_idt> live_after;
      for(const auto &succ : body.get_successors(*t_it))
      {
        const auto succ_live = live.find(succ);
        if(succ_live != live.end())
          live_after.insert(succ_live->second.begin(), succ_live->second.end());
      }
      std::unordered_set<irep_idt> gen, kill;
      gen_kill(**t_it, candidates, gen, kill);
      add_clause_reads(*t_it, clause_reads, candidates, gen);
      for(const auto &id : kill)
        live_after.erase(id);
      live_after.insert(gen.begin(), gen.end());
      auto &current = live[*t_it];
      if(current.size() != live_after.size())
      {
        current = std::move(live_after);
        changed = true;
      }
    }
  }
  return live[target];
}

/// Collect identifiers that are local to this loop, i.e., the variables that
/// need neither be havoced at the loop head nor be in the loop's write set.
///
/// 1. A variable declared inside the loop (i.e., there is a DECL instruction
///    for it in the loop) is a loop local: it gets a fresh nondeterministic
///    value at each iteration, and it does not exist outside of the loop.
/// 2. A variable declared outside the loop is a loop local if
///    - its address is not taken (it is not dirty), so no pointer can reach
///      it,
///    - nothing outside the loop uses it, other than its DECL and DEAD, and
///    - it is dead at the loop head: every path from the head overwrites the
///      whole variable before reading it.
///    Then the loop never reads a value that the variable had before an
///    iteration, so it need not be havoced, and no code after the loop reads a
///    value that the loop assigned to it, so the loop need not declare that it
///    assigns it. This is the case, for example, of temporaries that a
///    front-end declares at the start of a function.
///
/// The contract clauses of each loop count as reads at its head and at its
/// latch, where DFCC evaluates them (see \ref gen_clause_reads). So a variable
/// in the clauses of the loop itself is live at its head, and one in the
/// clauses of a loop that contains the loop or is disjoint from it is used
/// outside of the loop: neither is a loop local. A variable that only the
/// clauses of loops nested in the loop mention can be one.
///
/// A variable that is only read or written inside the loop is not a loop local
/// if the loop can read the value it had before an iteration, e.g., `t` in
/// `while(...) { if(i > 0) assert(t == 0); t = i; }`: it must be havoced.
std::unordered_set<irep_idt> gen_loop_locals_set(
  goto_functiont &goto_function,
  const dfcc_loop_nesting_graph_nodet &loop_node)
{
  const auto &loop = loop_node.instructions;

  std::unordered_set<irep_idt> loop_locals = gen_loop_declared_set(loop_node);

  // The variables declared outside the loop.
  std::unordered_set<irep_idt> declared_outside;
  Forall_goto_program_instructions(i_it, goto_function.body)
  {
    if(i_it->is_decl() && !loop.contains(i_it))
      declared_outside.insert(i_it->decl_symbol().get_identifier());
  }

  const instruction_idst clause_reads = gen_clause_reads(goto_function.body);

  // The variables declared outside the loop that are used inside and outside
  // of it, by instructions or by the contract clauses of loops.
  std::unordered_set<irep_idt> used_inside, used_outside;
  Forall_goto_program_instructions(i_it, goto_function.body)
  {
    std::unordered_set<irep_idt> ids;
    if(!i_it->is_decl() && !i_it->is_dead())
      gen_kill(*i_it, declared_outside, ids, ids);
    add_clause_reads(i_it, clause_reads, declared_outside, ids);
    auto &used = loop.contains(i_it) ? used_inside : used_outside;
    used.insert(ids.begin(), ids.end());
  }

  const dirtyt dirty(goto_function);
  std::unordered_set<irep_idt> candidates;
  for(const auto &id : used_inside)
  {
    if(
      loop_locals.find(id) == loop_locals.end() &&
      used_outside.find(id) == used_outside.end() && !dirty(id))
    {
      candidates.insert(id);
    }
  }
  if(candidates.empty())
    return loop_locals;

  for(const auto &id :
      live_at(goto_function.body, loop_node.head, candidates, clause_reads))
  {
    candidates.erase(id);
  }

  loop_locals.insert(candidates.begin(), candidates.end());
  return loop_locals;
}

std::unordered_set<irep_idt>
gen_loop_declared_set(const dfcc_loop_nesting_graph_nodet &loop)
{
  std::unordered_set<irep_idt> result;
  for(const auto &target : loop.instructions)
  {
    if(target->is_decl())
      result.insert(target->decl_symbol().get_identifier());
  }
  return result;
}

/// Find all identifiers in `src`.
static std::unordered_set<irep_idt>
find_symbol_identifiers(const goto_programt &src)
{
  std::unordered_set<irep_idt> identifiers;
  for(const auto &instruction : src.instructions)
  {
    // compute forward edges first
    switch(instruction.type())
    {
    case ASSERT:
    case ASSUME:
    case GOTO:
      find_symbols(instruction.condition(), identifiers);
      break;

    case FUNCTION_CALL:
      find_symbols(instruction.call_lhs(), identifiers);
      for(const auto &e : instruction.call_arguments())
        find_symbols(e, identifiers);
      break;
    case ASSIGN:
    case OTHER:

    case SET_RETURN_VALUE:
    case DECL:
    case DEAD:
      for(const auto &e : instruction.code().operands())
      {
        find_symbols(e, identifiers);
      }
      break;

    case END_THREAD:
    case END_FUNCTION:
    case ATOMIC_BEGIN:
    case ATOMIC_END:
    case SKIP:
    case LOCATION:
    case CATCH:
    case THROW:
    case START_THREAD:
      break;
    case NO_INSTRUCTION_TYPE:
    case INCOMPLETE_GOTO:
      UNREACHABLE;
      break;
    }
  }
  return identifiers;
}

/// Infer loop assigns in the given `loop`. Loop assigns should depend
/// on some identifiers in `candidate_targets`. `function_assigns_map`
/// contains the function contracts used to infer loop assigns of
/// function_call instructions.
static assignst dfcc_infer_loop_assigns_for_loop(
  const local_may_aliast &local_may_alias,
  const dfcc_loop_nesting_graph_nodet &loop,
  const std::unordered_set<irep_idt> &original_loop_locals,
  const std::unordered_set<irep_idt> &candidate_targets,
  message_handlert &message_handler,
  const namespacet &ns)
{
  // infer
  assignst assigns;
  infer_loop_assigns(local_may_alias, loop.instructions, assigns);

  // compute locals: the variables declared in the loop of the inlined
  // function (which include the locals of the inlined callees), and the loop
  // locals of the original function, computed before inlining so that they
  // are the same as those that instrumentation uses (see `dfcc_cfg_infot`).
  std::unordered_set<irep_idt> loop_locals = gen_loop_declared_set(loop);
  loop_locals.insert(original_loop_locals.begin(), original_loop_locals.end());

  // widen or drop targets that depend on loop-locals or are non-constant,
  // ie. depend on other locations assigned by the loop.
  // e.g: if the loop assigns {i, a[i]}, then a[i] is non-constant.
  havoc_utils_can_forward_propagatet is_constant(assigns, ns);
  assignst result;
  for(const auto &expr : assigns)
  {
    // Skip targets that only depend on non-visible identifiers.
    if(!depends_on(expr, candidate_targets))
    {
      continue;
    }

    if(depends_on(expr, loop_locals))
    {
      // Target depends on loop locals, attempt widening to the root object
      auto root_objects = dfcc_root_objects(expr);
      for(const auto &root_object : root_objects)
      {
        if(!depends_on(root_object, loop_locals))
        {
          address_of_exprt address_of_root_object(root_object);
          address_of_root_object.add_source_location() =
            root_object.source_location();
          result.emplace(
            make_object_whole_call_expr(address_of_root_object, ns));
        }
      }
    }
    else
    {
      address_of_exprt address_of_expr(expr);
      address_of_expr.add_source_location() = expr.source_location();
      // Widen assigns targets to object_whole if `expr` is a dereference or
      // with constant address.
      if(expr.id() == ID_dereference || !is_constant(address_of_expr))
      {
        // Target address is not constant, widening to the whole object
        result.emplace(make_object_whole_call_expr(address_of_expr, ns));
      }
      else
      {
        result.emplace(expr);
      }
    }
  }

  return result;
}

/// Remove assignments to `__CPROVER_dead_object` to avoid aliasing all targets
/// that are assigned to `__CPROVER_dead_object`.
static void remove_dead_object_assignment(goto_functiont &goto_function)
{
  Forall_goto_program_instructions(i_it, goto_function.body)
  {
    if(i_it->is_assign())
    {
      auto &lhs = i_it->assign_lhs();

      if(
        lhs.id() == ID_symbol &&
        to_symbol_expr(lhs).identifier() == CPROVER_PREFIX "dead_object")
      {
        i_it->turn_into_skip();
      }
    }
  }
}

/// Whether the first parameter of \p code_type is the write set that DFCC adds
/// to the functions it instruments, see dfcc_utilst::add_parameter. This
/// compares the base name rather than the type because the contract wrappers
/// that dfcc_swap_and_wrapt builds declare that parameter with type
/// CAR_SET_PTR, not WRITE_SET_PTR.
static bool has_write_set_parameter(const code_typet &code_type)
{
  const auto &parameters = code_type.parameters();
  return !parameters.empty() && parameters.front().get_base_name() ==
                                  dfcc_utilst::write_set_to_check_base_name;
}

/// DFCC instruments one function at a time: it adds the write set as the
/// first parameter of the function (see dfcc_utilst::add_parameter), and as
/// the first argument of the calls in its body of the functions it
/// instruments. Inlining, which binds the arguments of a call to the
/// parameters of the callee in order, then meets calls whose arguments do not
/// match those parameters: in a body that is not instrumented yet (such as the
/// copy of the function whose loops are inferred), a call of a function that
/// is instrumented already lacks the write set argument, and in a body that is
/// instrumented, a call of a function that is not instrumented yet has it.
/// This class makes them match, in a program and in the bodies of the
/// functions that inlining reaches from it: it adds a nil argument (meaning
/// "do not assign" to the inliner) for a write set parameter without an
/// argument, and removes a write set argument without a parameter. The bodies
/// of the functions are restored on destruction.
class write_set_argumentst
{
public:
  /// \param goto_functions: the functions that inlining \p program reaches
  /// \param [in,out] program: the program to inline, which keeps its changes
  /// \param write_set_type: the type of the write set arguments
  /// \param ns: the namespace
  write_set_argumentst(
    goto_functionst &goto_functions,
    goto_programt &program,
    const typet &write_set_type,
    const namespacet &ns)
    : goto_functions(goto_functions)
  {
    std::vector<irep_idt> work;
    std::unordered_set<irep_idt> seen;
    collect_callees(program, seen, work);
    fix_calls(program, write_set_type, ns);
    while(!work.empty())
    {
      const irep_idt id = work.back();
      work.pop_back();
      auto found = goto_functions.function_map.find(id);
      if(
        found == goto_functions.function_map.end() ||
        !found->second.body_available())
      {
        continue;
      }
      goto_programt &body = found->second.body;
      collect_callees(body, seen, work);
      if(!needs_fix(body, write_set_type, ns))
        continue;
      goto_programt fixed;
      fixed.copy_from(body);
      fix_calls(fixed, write_set_type, ns);
      saved.emplace_back(id, std::move(body));
      body = std::move(fixed);
    }
  }

  ~write_set_argumentst()
  {
    for(auto &entry : saved)
      goto_functions.function_map.at(entry.first).body =
        std::move(entry.second);
  }

  // Copies would restore the bodies twice.
  write_set_argumentst(const write_set_argumentst &) = delete;
  write_set_argumentst &operator=(const write_set_argumentst &) = delete;

private:
  goto_functionst &goto_functions;
  std::vector<std::pair<irep_idt, goto_programt>> saved;

  /// How the arguments of a call must change to match the parameters of its
  /// callee.
  enum class fixt
  {
    NONE,
    ADD_WRITE_SET,
    REMOVE_WRITE_SET
  };

  /// Adds the callees of the calls in \p program that are not in \p seen to
  /// \p seen and \p work.
  static void collect_callees(
    const goto_programt &program,
    std::unordered_set<irep_idt> &seen,
    std::vector<irep_idt> &work)
  {
    for(const auto &instruction : program.instructions)
    {
      if(
        instruction.is_function_call() &&
        instruction.call_function().id() == ID_symbol)
      {
        const irep_idt &callee_id =
          to_symbol_expr(instruction.call_function()).identifier();
        if(seen.insert(callee_id).second)
          work.push_back(callee_id);
      }
    }
  }

  /// How the arguments of \p instruction, if it is a call, must change to
  /// match the parameters of its callee.
  static fixt fix_for(
    const goto_programt::instructiont &instruction,
    const typet &write_set_type,
    const namespacet &ns)
  {
    if(
      !instruction.is_function_call() ||
      instruction.call_function().id() != ID_symbol)
    {
      return fixt::NONE;
    }

    const symbolt *callee = nullptr;
    if(
      ns.lookup(
        to_symbol_expr(instruction.call_function()).identifier(), callee) ||
      callee->type.id() != ID_code)
    {
      return fixt::NONE;
    }

    const code_typet &callee_type = to_code_type(callee->type);
    const auto &arguments = instruction.call_arguments();
    const bool has_argument =
      !arguments.empty() && (arguments.front().is_nil() ||
                             arguments.front().type() == write_set_type);
    if(has_write_set_parameter(callee_type))
      return has_argument ? fixt::NONE : fixt::ADD_WRITE_SET;

    // Remove a write set argument that the callee has no parameter for. The
    // functions of the cprover_contracts library take a write set of their
    // own as their first parameter, and keep their argument.
    if(
      has_argument && !arguments.front().is_nil() &&
      (callee_type.parameters().empty() ||
       callee_type.parameters().front().type() != write_set_type))
    {
      return fixt::REMOVE_WRITE_SET;
    }

    return fixt::NONE;
  }

  /// Whether the arguments of a call in \p program do not match the
  /// parameters of its callee.
  static bool needs_fix(
    const goto_programt &program,
    const typet &write_set_type,
    const namespacet &ns)
  {
    for(const auto &instruction : program.instructions)
    {
      if(fix_for(instruction, write_set_type, ns) != fixt::NONE)
        return true;
    }
    return false;
  }

  /// Makes the arguments of the calls in \p program match the parameters of
  /// their callees.
  static void fix_calls(
    goto_programt &program,
    const typet &write_set_type,
    const namespacet &ns)
  {
    for(auto &instruction : program.instructions)
    {
      switch(fix_for(instruction, write_set_type, ns))
      {
      case fixt::NONE:
        break;
      case fixt::ADD_WRITE_SET:
        instruction.call_arguments().insert(
          instruction.call_arguments().begin(), nil_exprt{});
        break;
      case fixt::REMOVE_WRITE_SET:
        instruction.call_arguments().erase(
          instruction.call_arguments().begin());
        break;
      }
    }
  }
};

void dfcc_infer_loop_assigns_for_function(
  std::map<std::size_t, assignst> &inferred_loop_assigns_map,
  goto_functionst &goto_functions,
  const goto_functiont &goto_function,
  const typet &write_set_type,
  message_handlert &message_handler,
  const namespacet &ns)
{
  messaget log(message_handler);

  // Collect all candidate targets---identifiers visible in `goto_function`.
  const auto candidate_targets = find_symbol_identifiers(goto_function.body);

  // We infer loop assigns based on the copy of `goto_function`.
  goto_functiont goto_function_copy;
  goto_function_copy.copy_from(goto_function);

  // Build the loop id map before inlining attempt. So that we can later
  // distinguish loops in the original body and loops added by inlining.
  const auto loop_nesting_graph =
    build_loop_nesting_graph(goto_function_copy.body);
  auto topsorted = loop_nesting_graph.topsort();
  // skip function without loop.
  if(topsorted.empty())
    return;

  // Map from targett in `goto_function_copy` to loop number.
  std::
    unordered_map<goto_programt::const_targett, std::size_t, const_target_hash>
      loop_number_map;

  // The loop locals of the original function, by loop number.
  std::map<std::size_t, std::unordered_set<irep_idt>> original_loop_locals;
  for(const auto id : topsorted)
  {
    loop_number_map.emplace(
      loop_nesting_graph[id].head, loop_nesting_graph[id].latch->loop_number);
    original_loop_locals[loop_nesting_graph[id].latch->loop_number] =
      gen_loop_locals_set(goto_function_copy, loop_nesting_graph[id]);
  }

  // We avoid inlining `malloc` and `free` whose variables are not assigns.
  auto malloc_body = goto_functions.function_map.extract(irep_idt("malloc"));
  auto free_body = goto_functions.function_map.extract(irep_idt("free"));

  // Make the write set arguments of the calls match the parameters of their
  // callees, see `write_set_argumentst`. This comes first, as the write
  // summaries map the parameters of a callee onto the arguments of a call.
  write_set_argumentst write_set_arguments(
    goto_functions, goto_function_copy.body, write_set_type, ns);

  // Replace the bodies of the functions that DFCC does not instrument by
  // summaries of their writes, see `dfcc_write_summary_bodiest`.
  dfcc_write_summary_bodiest summary_bodies{
    goto_functions, goto_function_copy.body, ns};

  // Inline all function calls in goto_function_copy; this is best-effort
  // inlining, we can safely ignore warnings here.
  null_message_handlert null_message_handler;
  goto_program_inline(
    goto_functions, goto_function_copy.body, ns, null_message_handler);
  // Replace the calls of the functions whose bodies `summary_bodies` removed
  // by the writes of their summaries.
  summary_bodies.apply(goto_function_copy.body);
  // Update the body to make sure all goto correctly jump to valid targets.
  goto_function_copy.body.update();
  // Build the loop graph after inlining.
  const auto inlined_loop_nesting_graph =
    build_loop_nesting_graph(goto_function_copy.body);

  // Alias analysis.
  remove_dead_object_assignment(goto_function_copy);
  local_may_aliast local_may_alias(goto_function_copy);

  auto inlined_topsorted = inlined_loop_nesting_graph.topsort();

  for(const auto inlined_id : inlined_topsorted)
  {
    // We only infer loop assigns for loops in the original function.
    if(
      loop_number_map.find(inlined_loop_nesting_graph[inlined_id].head) !=
      loop_number_map.end())
    {
      const auto loop_number =
        loop_number_map[inlined_loop_nesting_graph[inlined_id].head];
      const auto inlined_loop = inlined_loop_nesting_graph[inlined_id];

      inferred_loop_assigns_map[loop_number] = dfcc_infer_loop_assigns_for_loop(
        local_may_alias,
        inlined_loop,
        original_loop_locals[loop_number],
        candidate_targets,
        message_handler,
        ns);
    }
  }
  // Restore the function bodies of `malloc` and `free`.
  goto_functions.function_map.insert(std::move(malloc_body));
  goto_functions.function_map.insert(std::move(free_body));
}
