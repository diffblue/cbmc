/*******************************************************************\

Module: Widening of quantified variables used as array indices

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Widening of quantified variables used as array indices

#ifndef CPROVER_SOLVERS_SMT2_WIDEN_QUANTIFIED_VARIABLES_H
#define CPROVER_SOLVERS_SMT2_WIDEN_QUANTIFIED_VARIABLES_H

#include <util/expr.h>

#include <optional>

/// Rebind each variable `x` of a `forall` or `exists` in \p expr that
/// indexes an array with a wider index type.
///
/// Let `x` have a signed or unsigned bit-vector type of width `w`, and let
/// `W` be the widest index type of the arrays that `x` indexes, directly or
/// through a chain of integer casts that does not change the value read (see
/// \ref widened_index_width in widen_quantified_variables.cpp). If `W > w`,
/// `x` is replaced by a variable `y` of width `W` and the signedness of `x`,
/// whose name does not occur in the quantifier, and `y` is constrained to the
/// range of the type of `x`: by an implication for `forall`, by a conjunction
/// for `exists`. In the body, where `x` is free:
/// - each such array index becomes `y`, cast to the index type;
/// - each chain of integer casts of `x` that equals its outermost cast
///   applied to `x` becomes that cast applied to `y`;
/// - any other occurrence of `x` becomes `(type of x)y`.
/// As integer casts reduce modulo 2 to the power of their width and `y`
/// ranges over the values of `x`, the result is equivalent. Inner quantifiers
/// are rewritten first, and binders in the body that rebind `x` are left
/// unchanged.
///
/// The purpose is that array reads take the form `(select a y)` rather than
/// `(select a ((_ zero_extend W-w) x))`: cvc5 does not use a term as an
/// e-matching trigger when an interpreted operator is between a function or
/// array application and a bound variable.
/// \param expr: expression to rewrite
/// \return the rewritten expression, or an empty optional if \p expr has no
///   variable to rebind
std::optional<exprt> widen_quantified_variables(const exprt &expr);

#endif // CPROVER_SOLVERS_SMT2_WIDEN_QUANTIFIED_VARIABLES_H
