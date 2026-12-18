/*******************************************************************\

Module: May Be Same Object

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// May Be Same Object

#ifndef CPROVER_CPROVER_MAY_BE_SAME_OBJECT_H
#define CPROVER_CPROVER_MAY_BE_SAME_OBJECT_H

#include <util/std_expr.h> // IWYU pragma: keep

#include <unordered_set>

class namespacet;

/// Removes element and field address operators.
/// \param src: an address expression
/// \return The expression for the base object of \p src.
exprt strip_member_element(const exprt &src);

// check whether the given two addresses may point to same object
exprt may_be_same_object(
  const exprt &,
  const exprt &,
  const std::unordered_set<symbol_exprt, irep_hash> &address_taken,
  const namespacet &);

#endif // CPROVER_CPROVER_MAY_BE_SAME_OBJECT_H
