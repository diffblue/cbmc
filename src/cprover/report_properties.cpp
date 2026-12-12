/*******************************************************************\

Module: Solver

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Solver

#include "report_properties.h"

#include <util/console.h>

void report_properties(const std::vector<propertyt> &properties)
{
  irep_idt current_file, current_function;

  for(auto &property : properties)
  {
    const auto &l = property.source_location;

    if(l.get_function() != current_function)
    {
      if(!current_function.empty())
        consolet::out() << '\n';
      current_function = l.get_function();
      if(!current_function.empty())
      {
        current_file = l.get_file();
        if(!current_file.empty())
          consolet::out() << current_file << ' ';
        if(!l.get_function().empty())
          consolet::out() << "function " << l.get_function();
        consolet::out() << '\n';
      }
    }

    auto property_id = property.property_id();
    consolet::out() << consolet::faint << '[';
    if(property_id.empty())
      consolet::out() << '?';
    else
      consolet::out() << property_id;
    consolet::out() << ']' << consolet::reset;

    if(l.get_file() != current_file)
      consolet::out() << ' ' << l.get_file();

    if(!l.get_line().empty())
      consolet::out() << " line " << l.get_line();

    auto comment = l.get_comment();
    if(!comment.empty())
      consolet::out() << ' ' << comment;

    consolet::out() << ": ";

    switch(property.status)
    {
    case propertyt::PASS:
      consolet::out() << consolet::green << "SUCCESS" << consolet::reset;
      break;

    case propertyt::REFUTED:
      consolet::out() << consolet::red << "REFUTED" << consolet::reset;
      break;

    case propertyt::ERROR:
      consolet::out() << consolet::red << consolet::bold << "ERROR"
                      << consolet::reset;
      break;

    case propertyt::DROPPED:
      consolet::out() << consolet::red << consolet::bold << "DROPPED"
                      << consolet::reset;
      break;

    case propertyt::UNKNOWN:
      consolet::out() << consolet::yellow << "UNKNOWN" << consolet::reset;
      break;
    }

#if 0
    consolet::out()
      << ' ' << consolet::faint << std::setw(1) << std::setprecision(1)
      << std::chrono::duration<double>(property.stop - property.start).count()
      << 's' << consolet::reset;
#endif

    consolet::out() << '\n';
  }
}

// Modelled in Lean: lean/chc_solver/ChcSolver/Impl/Solver.lean,
// overallOutcome.  Theorems: overallOutcome_allPass, allPass_sound and
// overallOutcome_order_dependent
// (lean/chc_solver/ChcSolver/Proof/Report.lean).  The last of those is a
// defect: this fold has no priority order, so one REFUTED and one DROPPED
// property give ERROR or SOME_FAIL depending on their order.  See finding F4
// in lean/chc_solver/AUDIT.md.
solver_resultt overall_outcome(const std::vector<propertyt> &properties)
{
  // An error outranks a definite failure, which outranks a property we have
  // given up on, which outranks a pass.  This is the order that operator&= on
  // property_statust uses (src/goto-checker/properties.cpp), so that cprover
  // and cbmc agree on what to report for a mixture of verdicts.
  bool some_error = false, some_fail = false, some_unknown = false;

  for(auto &property : properties)
    switch(property.status)
    {
    case propertyt::ERROR:
      some_error = true;
      break;

    case propertyt::REFUTED:
      some_fail = true;
      break;

    case propertyt::DROPPED:
    case propertyt::UNKNOWN:
      some_unknown = true;
      break;

    case propertyt::PASS:
      break;
    }

  if(some_error)
    return solver_resultt::ERROR;
  else if(some_fail)
    return solver_resultt::SOME_FAIL;
  else if(some_unknown)
    return solver_resultt::ERROR;
  else
    return solver_resultt::ALL_PASS;
}
