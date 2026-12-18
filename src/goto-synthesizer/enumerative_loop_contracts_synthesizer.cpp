/*******************************************************************\

Module: Enumerative Loop Contracts Synthesizer

Author: Qinheping Hu

\*******************************************************************/

/// \file
/// Enumerative Loop Contracts Synthesizer

#include "enumerative_loop_contracts_synthesizer.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/find_symbols.h>
#include <util/format_expr.h>
#include <util/pointer_predicates.h>
#include <util/prefix.h>
#include <util/replace_symbol.h>
#include <util/simplify_expr.h>

#include <analyses/local_may_alias.h>
#include <analyses/natural_loops.h>
#include <goto-checker/properties.h>
#include <goto-instrument/contracts/cfg_info.h>
#include <goto-instrument/contracts/utils.h>
#include <goto-instrument/havoc_utils.h>
#include <goto-instrument/loop_utils.h>

#include "cegis_evaluator.h"
#include "cegis_verifier.h"
#include "expr_enumerator.h"

#include <algorithm>

// substitute all tmp_post variables with their origins in `expr`
void replace_tmp_post(
  exprt &dest,
  const std::unordered_map<exprt, exprt, irep_hash> &tmp_post_map)
{
  replace_symbolt r;
  for(const auto &tmp_post_entry : tmp_post_map)
  {
    INVARIANT(
      can_cast_expr<symbol_exprt>(tmp_post_entry.first),
      "tmp_post variables must be symbol expression.");
    const auto &tmp_post_symbol =
      expr_dynamic_cast<symbol_exprt>(tmp_post_entry.first);
    r.insert(tmp_post_symbol, tmp_post_entry.second);
  }
  r.replace(dest);
}

std::vector<exprt> construct_terminals(const std::set<symbol_exprt> &symbols)
{
  // Construct a vector of terminal expressions.
  // Terminals include:
  //   1: scalar type variables and their loop_entry version.
  //   2: offsets of pointers and loop_entry of pointers.
  //   3: constants 0 and 1.

  std::vector<exprt> result;
  for(const auto &e : symbols)
  {
    if(e.type().id() == ID_unsignedbv)
    {
      // For a variable v with primitive type, we add
      // v, __CPROVER_loop_entry(v)
      // into the result.
      result.push_back(typecast_exprt(e, size_type()));
      result.push_back(
        typecast_exprt(unary_exprt(ID_loop_entry, e, e.type()), size_type()));
    }
    if((e.type().id() == ID_signedbv))
    {
      result.push_back(e);
      result.push_back(unary_exprt(ID_loop_entry, e, e.type()));
    }
    if((e.type().id() == ID_pointer))
    {
      // For a variable v with pointer type, we add
      // __CPROVER_pointer_offset(v),
      // __CPROVER_pointer_offset(__CPROVER_loop_entry(v))
      // into the result.
      result.push_back(pointer_offset_exprt(e, size_type()));
      result.push_back(pointer_offset_exprt(
        unary_exprt(ID_loop_entry, e, e.type()), size_type()));
    }
  }
  result.push_back(from_integer(1, signed_short_int_type()));
  result.push_back(from_integer(0, signed_short_int_type()));
  return result;
}

void enumerative_loop_contracts_synthesizert::init_candidates()
{
  for(auto &function_p : goto_model.goto_functions.function_map)
  {
    natural_loops_mutablet natural_loops;
    natural_loops(function_p.second.body);

    // TODO: use global may alias instead.
    local_may_aliast local_may_alias(function_p.second);

    // Initialize invariants for unannotated loops as true
    for(const auto &loop_head_and_content : natural_loops.loop_map)
    {
      // Ignore empty loops and self-looped node.
      if(loop_head_and_content.second.size() <= 1)
        continue;

      goto_programt::targett loop_end =
        get_loop_end_from_loop_head_and_content_mutable(
          loop_head_and_content.first, loop_head_and_content.second);

      loop_idt new_id(function_p.first, loop_end->loop_number);
      loop_cfg_infot cfg_info(function_p.second, loop_head_and_content.second);

      log.progress() << "Initialize candidates for the loop at "
                     << loop_end->source_location() << messaget::eom;

      // Turn do while loops of form
      //
      // do
      // { loop body }
      // while (0)
      //
      // into non-loop block
      //
      // { loop body }
      // skip
      //
      if(
        loop_end->is_goto() &&
        simplify_expr(loop_end->condition(), ns) == false_exprt())
      {
        loop_end->turn_into_skip();
        continue;
      }

      // we only synthesize invariants and assigns for unannotated loops
      if(loop_end->condition().find(ID_C_spec_loop_invariant).is_nil())
      {
        // Store the loop guard if exists.
        auto loop_head = get_loop_head(
          loop_end->loop_number,
          goto_model.goto_functions.function_map[function_p.first]);

        if(loop_head->has_condition())
          neg_guards[new_id] = loop_head->condition();

        // Initialize invariant clauses as `true`.
        in_invariant_clause_map[new_id] = true_exprt();
        pos_invariant_clause_map[new_id] = true_exprt();

        // Initialize assigns clauses.
        if(loop_end->condition().find(ID_C_spec_assigns).is_nil())
        {
          assigns_map[new_id] = {};

          // Infer loop assigns using alias analysis.
          get_assigns(
            local_may_alias, loop_head_and_content.second, assigns_map[new_id]);

          // Don't check assignable for CPROVER symbol
          for(auto it = assigns_map[new_id].begin();
              it != assigns_map[new_id].end();) // no ++it
          {
            if(auto symbol_expr = expr_try_dynamic_cast<symbol_exprt>(*it))
            {
              if(has_prefix(
                   id2string(symbol_expr->identifier()), CPROVER_PREFIX))
              {
                it = assigns_map[new_id].erase(it);
                continue;
              }
            }

            ++it;
          };

          // remove loop-local symbols from the inferred set
          cfg_info.erase_locals(assigns_map[new_id]);

          // If the set contains pairs (i, a[i]),
          // we widen them to (i, __CPROVER_POINTER_OBJECT(a))
          widen_assigns(assigns_map[new_id], ns);
        }
      }
    }
  }
  log.debug() << "Finished candidates initialization." << messaget::eom;
}

void enumerative_loop_contracts_synthesizert::synthesize_assigns(
  const exprt &checked_pointer,
  const std::list<loop_idt> cause_loop_ids)
{
  auto new_assign = checked_pointer;

  // Add the new assigns target to the most-inner loop that doesn't contain
  // the new assigns target yet.
  for(const auto &loop_id : cause_loop_ids)
  {
    // Widen index and dereference to whole object.
    if(new_assign.id() == ID_index || new_assign.id() == ID_dereference)
    {
      address_of_exprt address_of_new_assigns(new_assign);
      havoc_utils_can_forward_propagatet is_constant(assigns_map[loop_id], ns);
      if(!is_constant(address_of_new_assigns))
      {
        new_assign = pointer_object(address_of_new_assigns);
      }
    }

    const auto &source_location =
      get_loop_head(
        loop_id.loop_number,
        goto_model.goto_functions.function_map[loop_id.function_id])
        ->source_location();

    // Simplify expr to avoid offset that is out of scope.
    // In the case of nested loops, After widening, pointer_object(ptr + i)
    // can contain the pointer ptr in the scope of both loops, and the offset
    // i which is only in the scope of the inner loop.
    // After simplification, pointer_object(ptr + i) -> pointer_object(ptr).
    new_assign = simplify_expr(new_assign, ns);
    new_assign.add_source_location() = source_location;

    // Avoid adding same target.
    if(assigns_map[loop_id].insert(new_assign).second)
      return;
  }
  log.warning() << "Failed to synthesize a new assigns target for "
                << format(new_assign) << messaget::eom;
}

void enumerative_loop_contracts_synthesizert::build_tmp_post_map()
{
  for(auto &goto_function : goto_model.goto_functions.function_map)
  {
    for(const auto &instruction : goto_function.second.body.instructions)
    {
      // tmp_post variables are symbol lhs of ASSIGN.
      if(!instruction.is_assign() || instruction.assign_lhs().id() != ID_symbol)
        continue;

      const auto symbol_lhs =
        expr_try_dynamic_cast<symbol_exprt>(instruction.assign_lhs());

      // tmp_post variables have identifiers with the prefix tmp::tmp_post.
      if(
        id2string(symbol_lhs->identifier()).find("tmp::tmp_post") !=
        std::string::npos)
      {
        tmp_post_map[instruction.assign_lhs()] = instruction.assign_rhs();
      }
    }
  }
}

std::set<symbol_exprt>
enumerative_loop_contracts_synthesizert::compute_dependent_symbols(
  const loop_idt &cause_loop_id,
  const exprt &new_clause,
  const std::set<exprt> &live_vars)
{
  // We overapproximate dependent symbols as all symbols in live variables.
  // The caller may narrow this set using proof-relevant variables from
  // the unsat core (see synthesize_all).

  std::set<symbol_exprt> result;
  for(const auto &e : live_vars)
    find_symbols(e, result);

  // Erase all variables added during loop transformations---they are not in
  // the original symbol table.
  for(auto it = result.begin(); it != result.end();)
  {
    if(original_symbol_table.lookup(it->identifier()) == nullptr)
    {
      it = result.erase(it);
    }
    else
      it++;
  }

  return result;
}

exprt enumerative_loop_contracts_synthesizert::synthesize_range_predicate(
  const exprt &violated_predicate)
{
  // For the case where the violated predicate is dependent on no instruction
  // other than loop havocing, the violated_predicate is
  // WLP(loop_body_before_violation, violated_predicate).
  // TODO: implement a more complete WLP algorithm.
  return violated_predicate;
}

exprt enumerative_loop_contracts_synthesizert::synthesize_same_object_predicate(
  const exprt &checked_pointer)
{
  // The same object predicate says that the checked pointer points to the
  // same object as it pointed before entering the loop.
  // It works for the array-manipulating loops where only offset of pointer
  // are modified but not the object pointers point to.
  return same_object(
    checked_pointer, unary_exprt(ID_loop_entry, checked_pointer));
}

exprt enumerative_loop_contracts_synthesizert::synthesize_strengthening_clause(
  const std::vector<exprt> terminal_symbols,
  const loop_idt &cause_loop_id,
  const irep_idt &violation_id,
  const std::vector<cext> &cexs)
{
  // Synthesis of strengthening clauses is a enumerate-and-check process.
  // We first construct the enumerator for the following grammar.
  // And then enumerate clause and check that if it can make the invariant
  // inductive.

  // Initialize factory representing grammar
  // StartBool -> StartBool && StartBool | Start == Start
  //              | StartBool <= StartBool | StartBool < StartBool
  // Start -> Start + Start | terminal_symbols
  // where a0, and a1 are symbol expressions.
  enumerator_factoryt factory = enumerator_factoryt(ns);
  recursive_enumerator_placeholdert start_bool_ph(factory, "StartBool", ns);
  recursive_enumerator_placeholdert start_ph(factory, "Start", ns);

  // terminals
  expr_sett leafexprs(terminal_symbols.begin(), terminal_symbols.end());

  // rules for Start
  enumeratorst start_args;
  // Start -> terminals
  leaf_enumeratort leaf_g(leafexprs, ns);
  start_args.push_back(&leaf_g);

  // Start -> Start + Start
  binary_functional_enumeratort plus_g(
    ID_plus,
    start_ph,
    start_ph,
    [](const partitiont &partition) {
      if(partition.size() <= 1)
        return true;
      return partition.front() == 1;
    },
    ns);
  start_args.push_back(&plus_g);

  // rules for StartBool
  enumeratorst start_bool_args;
  // StartBool -> StartBool && StartBool
  binary_functional_enumeratort and_g(ID_and, start_bool_ph, start_bool_ph, ns);
  start_bool_args.push_back(&and_g);
  // StartBool -> Start == Start
  binary_functional_enumeratort equal_g(ID_equal, start_ph, start_ph, ns);
  start_bool_args.push_back(&equal_g);
  // StartBool -> Start <= Start
  binary_functional_enumeratort le_g(ID_le, start_ph, start_ph, ns);
  start_bool_args.push_back(&le_g);
  // StartBool -> Start < Start
  binary_functional_enumeratort lt_g(ID_lt, start_ph, start_ph, ns);
  start_bool_args.push_back(&lt_g);

  // add the two nonterminals to the factory
  factory.attach_productions("Start", start_args);
  factory.attach_productions("StartBool", start_bool_args);

  // size of candidates we are searching now,
  // starting from 0
  size_t size_bound = 0;

  // Count how many candidates are filtered out by the quick filter.
  size_t count_all = 0;
  size_t count_filtered = 0;

  // Maximum AST size for candidate expressions. Beyond this, the
  // grammar produces too many candidates to enumerate in reasonable time.
  static constexpr size_t max_enumeration_size = 20;

  // Start to enumerate and check.
  while(size_bound < max_enumeration_size)
  {
    size_bound++;
    size_t candidates_at_size = 0;

    // generate candidate and verify
    for(auto strengthening_candidate : start_bool_ph.enumerate(size_bound))
    {
      candidates_at_size++;
      log.debug() << "Verifying candidate: " << format(strengthening_candidate)
                  << messaget::eom;
      invariant_mapt new_in_clauses = invariant_mapt(in_invariant_clause_map);
      new_in_clauses[cause_loop_id] =
        and_exprt(new_in_clauses[cause_loop_id], strengthening_candidate);
      invariant_mapt new_pos_clauses = invariant_mapt(pos_invariant_clause_map);
      new_pos_clauses[cause_loop_id] =
        and_exprt(new_pos_clauses[cause_loop_id], strengthening_candidate);
      const auto &combined_invariant = combine_in_and_post_invariant_clauses(
        new_in_clauses, new_pos_clauses, neg_guards);

      // Quick filter:
      // Rule out a candidate if its evaluation is inconsistent with examples.
      cegis_evaluatort evaluator(strengthening_candidate, cexs);
      count_all++;
      if(!evaluator.evaluate())
      {
        count_filtered++;
        continue;
      }

      // The verifier we use to check current invariant candidates.
      cegis_verifiert verifier(
        combined_invariant, assigns_map, goto_model, options, log);

      // A good strengthening clause if
      // 1. all checks pass, or
      // 2. the loop invariant is inductive and hold upon the entry.
      const auto &return_cex = verifier.verify();
      if(
        !return_cex.has_value() ||
        (verifier.properties.at(violation_id).status !=
           property_statust::FAIL &&
         return_cex->violation_type !=
           cext::violation_typet::cex_not_hold_upon_entry &&
         return_cex->violation_type !=
           cext::violation_typet::cex_not_preserved))
      {
        log.progress() << "Quick filter: " << count_filtered << " out of "
                       << count_all << " candidates were filtered out.\n";
        return strengthening_candidate;
      }
    }
    log.progress() << "Enumeration size " << size_bound << ": checked "
                   << candidates_at_size << " candidates (" << count_all
                   << " total, " << count_filtered << " filtered)"
                   << messaget::eom;
  }

  log.warning() << "Failed to synthesize a strengthening clause after "
                << "enumerating " << count_all << " candidates up to size "
                << max_enumeration_size << messaget::eom;
  return true_exprt();
}

invariant_mapt enumerative_loop_contracts_synthesizert::synthesize_all()
{
  init_candidates();
  build_tmp_post_map();

  // The invariants we are going to synthesize and verify are the combined
  // invariants from in- and post- invariant clauses.
  auto combined_invariant = combine_in_and_post_invariant_clauses(
    in_invariant_clause_map, pos_invariant_clause_map, neg_guards);

  // The verifier we use to check current invariant candidates.
  cegis_verifiert verifier(
    combined_invariant, assigns_map, goto_model, options, log);

  // Set of symbols the violation may be dependent on.
  // We enumerate strengthening clauses built from symbols from the set.
  std::set<symbol_exprt> dependent_symbols;
  // Set of symbols we used to enumerate strengthening clauses.
  std::vector<exprt> terminal_symbols;

  log.debug() << "Start the first synthesis iteration." << messaget::eom;
  auto return_cex = verifier.verify();

  // Counterexamples we have seen.
  std::vector<cext> cexs;

  while(return_cex.has_value())
  {
    cexs.push_back(return_cex.value());
    exprt new_invariant_clause = true_exprt();
    // Synthesize the new_clause
    // We use difference strategies for different type of violations.
    switch(return_cex->violation_type)
    {
    case cext::violation_typet::cex_out_of_boundary:
      new_invariant_clause =
        synthesize_range_predicate(return_cex->violated_predicate);
      break;

    case cext::violation_typet ::cex_null_pointer:
      new_invariant_clause =
        synthesize_same_object_predicate(return_cex->checked_pointer);
      break;

    case cext::violation_typet::cex_assignable:
      synthesize_assigns(
        return_cex->checked_pointer, return_cex->cause_loop_ids);
      break;

    case cext::violation_typet::cex_other:
      // Update the dependent symbols.
      dependent_symbols = compute_dependent_symbols(
        return_cex->cause_loop_ids.front(),
        new_invariant_clause,
        return_cex->live_variables);

      // Narrow dependent symbols using proof-relevant variables from
      // properties that passed. This identifies which variables actually
      // matter for the proof, reducing the enumeration search space.
      if(!verifier.proof_relevant_symbols.empty())
      {
        std::set<symbol_exprt> narrowed;
        std::set_intersection(
          dependent_symbols.begin(),
          dependent_symbols.end(),
          verifier.proof_relevant_symbols.begin(),
          verifier.proof_relevant_symbols.end(),
          std::inserter(narrowed, narrowed.end()));
        if(!narrowed.empty())
        {
          log.debug() << "Narrowed dependent symbols from "
                      << dependent_symbols.size() << " to " << narrowed.size()
                      << " using proof-relevant variables" << messaget::eom;
          dependent_symbols = std::move(narrowed);
        }
      }
      [[fallthrough]];
    case cext::violation_typet::cex_not_preserved:
      // When reached directly (not via fallthrough from cex_other),
      // dependent_symbols may be empty. Compute them from live variables.
      if(dependent_symbols.empty())
      {
        dependent_symbols = compute_dependent_symbols(
          return_cex->cause_loop_ids.front(),
          new_invariant_clause,
          return_cex->live_variables);
      }
      terminal_symbols = construct_terminals(dependent_symbols);
      new_invariant_clause = synthesize_strengthening_clause(
        terminal_symbols,
        return_cex->cause_loop_ids.front(),
        verifier.target_violation_id,
        cexs);
      break;

    case cext::violation_typet::cex_not_hold_upon_entry:
      log.warning()
        << "Unsupported violation type: invariant does not hold upon entry. "
        << "Skipping this counterexample." << messaget::eom;
      break;
    }

    // Assigns map has already been updated in the switch block.
    // Update invariants map for other types of violations.
    if(return_cex->violation_type != cext::violation_typet::cex_assignable)
    {
      INVARIANT(!return_cex->cause_loop_ids.empty(), "No cause loop found!");
      INVARIANT(
        new_invariant_clause != true_exprt(),
        "failed to synthesized meaningful clause");

      // There could be tmp_post variables in the synthesized clause.
      // We substitute them with their original variables.
      replace_tmp_post(new_invariant_clause, tmp_post_map);

      const auto &cause_loop_id = return_cex->cause_loop_ids.front();
      // Update the dependent symbols.
      dependent_symbols = compute_dependent_symbols(
        cause_loop_id, new_invariant_clause, return_cex->live_variables);

      // add the new clause to the candidate invariants.
      if(
        return_cex->violation_location ==
        cext::violation_locationt::in_condition)
      {
        // When the violation happens in the loop guard, the new clause
        // should hold for the both cases of
        // 1. loop guard holds        --- loop_guard -> in_invariant
        // 2. loop guard doesn't hold --- !loop_guard -> pos_invariant
        in_invariant_clause_map[cause_loop_id] = and_exprt(
          in_invariant_clause_map[cause_loop_id], new_invariant_clause);
        pos_invariant_clause_map[cause_loop_id] = and_exprt(
          pos_invariant_clause_map[cause_loop_id], new_invariant_clause);
      }
      else if(
        return_cex->violation_location == cext::violation_locationt::in_loop)
      {
        // When the violation happens in the loop body, the new clause
        // should hold for the case of
        // loop guard holds        --- loop_guard -> in_invariant
        in_invariant_clause_map[cause_loop_id] = and_exprt(
          in_invariant_clause_map[cause_loop_id], new_invariant_clause);
      }
      else
      {
        // When the violation happens after the loop body, the new clause
        // should hold for the case of
        // loop guard doesn't hold --- !loop_guard -> pos_invariant
        pos_invariant_clause_map[cause_loop_id] = and_exprt(
          pos_invariant_clause_map[cause_loop_id], new_invariant_clause);
      }

      // Re-combine invariant clauses and update the candidate map.
      combined_invariant = combine_in_and_post_invariant_clauses(
        in_invariant_clause_map, pos_invariant_clause_map, neg_guards);
    }

    return_cex = verifier.verify();
  }

  log.result() << "result : " << log.green << "PASS" << log.reset
               << messaget::eom;

  return combined_invariant;
}

exprt enumerative_loop_contracts_synthesizert::synthesize(loop_idt loop_id)
{
  return true_exprt();
}
