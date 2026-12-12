/*******************************************************************\

Module: Detection for Uninitialized Local Variables

Author: Daniel Kroening

Date: January 2010

\*******************************************************************/

/// \file
/// Detection for Uninitialized Local Variables

#ifndef CPROVER_ANALYSES_UNINITIALIZED_DOMAIN_H
#define CPROVER_ANALYSES_UNINITIALIZED_DOMAIN_H

#include <util/threeval.h>

#include "ai.h"

#include <optional>
#include <utility>
#include <vector>

class symbolt;

/// The parts of a local variable whose initialization is tracked
/// separately: the components of a variable of struct type, named
/// `identifier.component`, and the variable itself, named `identifier`,
/// for any other type.
/// \param symbol: the variable
/// \param ns: namespace to resolve struct tags
/// \return the names of the parts
std::vector<irep_idt>
uninitialized_cells(const symbolt &symbol, const namespacet &ns);

/// The variable that is accessed by \p expr, if any, and the component of
/// it that the access is limited to: \p expr is a symbol, or a sequence of
/// member and index expressions applied to a symbol.
/// \param expr: the expression
/// \return the identifier of the variable and the name of its component
///   that is accessed (empty if the whole variable is accessed), or an empty
///   optional if \p expr is not an access to a variable
std::optional<std::pair<irep_idt, irep_idt>>
uninitialized_access(const exprt &expr);

class uninitialized_domaint:public ai_domain_baset
{
public:
  uninitialized_domaint():has_values(false)
  {
  }

  // Parts of locals (see uninitialized_cells) that are declared but may not
  // be initialized
  typedef std::set<irep_idt> uninitializedt;
  uninitializedt uninitialized;

  void transform(
    const irep_idt &function_from,
    trace_ptrt trace_from,
    const irep_idt &function_to,
    trace_ptrt trace_to,
    ai_baset &ai,
    const namespacet &ns) final override;

  void output(
    std::ostream &out,
    const ai_baset &ai,
    const namespacet &ns) const final;

  void make_top() final override
  {
    uninitialized.clear();
    has_values=tvt(true);
  }

  void make_bottom() final override
  {
    uninitialized.clear();
    has_values=tvt(false);
  }

  bool is_top() const override final
  {
    DATA_INVARIANT(!has_values.is_true() || uninitialized.empty(),
                   "If domain is top, the uninitialized set must be empty");
    return has_values.is_true();
  }

  bool is_bottom() const override final
  {
    DATA_INVARIANT(!has_values.is_false() || uninitialized.empty(),
                   "If domain is bottom, the uninitialized set must be empty");
    return has_values.is_false();
  }

  // returns true iff there is something new
  bool
  merge(const uninitialized_domaint &other, trace_ptrt from, trace_ptrt to);

private:
  tvt has_values;

  void assign(const exprt &lhs);
};

typedef ait<uninitialized_domaint>
  uninitialized_analysist;

#endif // CPROVER_ANALYSES_UNINITIALIZED_DOMAIN_H
