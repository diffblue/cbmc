/*******************************************************************\

Module: Symbolic Execution

Author: Kiro

\*******************************************************************/

/// \file
/// Sets of constants that L2 SSA names may be

#ifndef CPROVER_GOTO_SYMEX_CONSTANT_SETS_H
#define CPROVER_GOTO_SYMEX_CONSTANT_SETS_H

#include <util/expr.h>
#include <util/irep_hash.h>
#include <util/mp_arith.h>
#include <util/sharing_map.h>
#include <util/std_expr.h>

#include <memory>
#include <optional>
#include <utility>
#include <vector>

class namespacet;
class ssa_exprt;

/// For L2 SSA names that symbolic execution assigned one of several
/// constants, the set of those constants. A name gets a set when it is
/// assigned a conditional expression (as the phi functions of control-flow
/// merges are) whose cases are constants or names with sets, or a copy of a
/// name with a set. Constant propagation, in contrast, keeps a merged value
/// only if both sides are the same constant.
///
/// The sets decide expressions of such a value, for example `x == 3` where
/// `x` is 1 or 2: each constant of the set must give the same result. Each L2
/// name is assigned exactly once in an equation, so its set holds wherever
/// the name occurs, on every path through the program.
///
/// Values of types that contain pointers get no sets: value sets track the
/// objects that pointers may point to, and they drop the targets that the
/// conditions of branches exclude, which a set of constants would keep.
///
/// The sets are persistent: copies of a name share its set, and a merge of a
/// set with a few constants shares the set's representation. Comparisons of
/// an integer value itself with constants, and Boolean combinations of those,
/// are decided from the set's least and greatest constant and from membership,
/// mostly without visiting every constant of the set.
class constant_setst
{
public:
  /// Record the constants that \p l2_lhs may be, given that it is assigned
  /// \p rhs (L2).
  void record(const ssa_exprt &l2_lhs, const exprt &rhs, const namespacet &ns);

  /// \p expr (L2) evaluated with the set of its one symbol: the constant
  /// that \p expr is for each of the set's constants, if that is the same for
  /// all of them; else (also when \p expr has no or several symbols, or its
  /// symbol has no set) nothing.
  std::optional<exprt> evaluate(const exprt &expr, const namespacet &ns) const;

  /// If \p condition (L2) has one symbol and all constants of its set but one
  /// make \p condition false: the symbol and that constant, which is the
  /// symbol's value where \p condition holds.
  std::optional<std::pair<symbol_exprt, exprt>>
  only_value(const exprt &condition, const namespacet &ns) const;

  /// The constants of the set of \p l2_identifier, in no particular order, or
  /// nothing if it has no set.
  std::optional<std::vector<exprt>>
  constants(const irep_idt &l2_identifier) const;

  bool empty() const
  {
    return sets.empty();
  }

  /// A set of constants.
  struct sett
  {
    /// the constants (the mapped values are not used)
    sharing_mapt<exprt, bool, false, irep_hash> constants;
    /// whether all constants are integer constants, and their least and
    /// greatest value if so
    bool integers = true;
    mp_integer least, greatest;

    void insert(const exprt &constant);
  };

private:
  /// The sets, by L2 identifier (each with at least two constants).
  sharing_mapt<irep_idt, std::shared_ptr<const sett>> sets;

  const sett *find(const irep_idt &l2_identifier) const;
};

#endif // CPROVER_GOTO_SYMEX_CONSTANT_SETS_H
