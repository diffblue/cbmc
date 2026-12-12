/*******************************************************************\

Module: Solver

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Equality Propagation

#ifndef CPROVER_CPROVER_SOLVER_H
#define CPROVER_CPROVER_SOLVER_H

#include <vector>

class exprt;
class namespacet;

enum class solver_resultt
{
  ALL_PASS,
  SOME_FAIL,
  ERROR
};

class solver_optionst
{
public:
  bool trace;
  bool verbose;
  std::size_t loop_limit;

  /// maximum number of obligations examined by the bounded refutation
  /// search that precedes giving up on a property; 0 disables it
  std::size_t refutation_limit = 0;
};

solver_resultt
solver(const std::vector<exprt> &, const solver_optionst &, const namespacet &);

#endif // CPROVER_CPROVER_SOLVER_H
