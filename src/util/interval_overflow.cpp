/*******************************************************************\

Module: Overflow predicates over integer intervals

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Evaluation of the overflow predicates over integer intervals

#include "interval_overflow.h"

#include "arith_tools.h"
#include "bitvector_types.h"

#include <algorithm>
#include <initializer_list>
#include <optional>
#include <vector>

namespace
{
/// The smallest and the largest value of an interval
struct boundst
{
  mp_integer lower;
  mp_integer upper;
};

/// The values in \p interval that an expression of \p type can take.
/// \return The bounds of these values, or an empty optional if \p type is not
///   a signed or unsigned bit-vector type or there are no such values
std::optional<boundst>
bounds(const typet &type, const integer_intervalt &interval)
{
  if(!can_cast_type<integer_bitvector_typet>(type))
    return {};

  const auto &bv_type = to_integer_bitvector_type(type);
  boundst result{bv_type.smallest(), bv_type.largest()};
  if(interval.lower_set)
    result.lower = std::max(result.lower, interval.lower);
  if(interval.upper_set)
    result.upper = std::min(result.upper, interval.upper);

  if(result.lower > result.upper)
    return {};

  return result;
}

/// The smallest interval that contains all of \p values
boundst hull(std::initializer_list<mp_integer> values)
{
  return {std::min(values), std::max(values)};
}

/// Whether the exact results in \p result are representable in \p type, which
/// is a signed or unsigned bit-vector type.
/// \return False if all results are representable, true if none is, and
///   unknown otherwise
tvt not_representable(const boundst &result, const typet &type)
{
  const auto &bv_type = to_integer_bitvector_type(type);
  const mp_integer smallest = bv_type.smallest();
  const mp_integer largest = bv_type.largest();

  if(result.lower >= smallest && result.upper <= largest)
    return tvt{false};
  else if(result.upper < smallest || result.lower > largest)
    return tvt{true};
  else
    return tvt::unknown();
}

/// \return The common value of \p values if they all agree, and unknown
///   otherwise
tvt combine(const std::vector<tvt> &values)
{
  if(values.empty())
    return tvt::unknown();

  for(const auto &value : values)
  {
    if(value != values.front())
      return tvt::unknown();
  }

  return values.front();
}

/// Evaluate \ref shl_overflow_exprt, following its encoding in
/// boolbvt::convert_binary_overflow: a negative distance is not an overflow;
/// a distance greater than the width overflows for any non-zero value; any
/// other distance overflows when the exact result of multiplying by the
/// corresponding power of two is not representable.
tvt shl_overflow(
  const typet &type,
  const boundst &value,
  const boundst &distance)
{
  const mp_integer width = to_bitvector_type(type).get_width();
  std::vector<tvt> results;

  if(distance.lower < 0)
    results.push_back(tvt{false});

  const mp_integer lower = std::max(distance.lower, mp_integer{0});
  const mp_integer upper = std::min(distance.upper, width);
  if(lower <= upper)
  {
    // value * 2^distance is monotonic in either argument when the other one is
    // fixed, hence the extremes are found at the corners
    const mp_integer lower_factor = power(2, lower);
    const mp_integer upper_factor = power(2, upper);
    results.push_back(not_representable(
      hull(
        {value.lower * lower_factor,
         value.lower * upper_factor,
         value.upper * lower_factor,
         value.upper * upper_factor}),
      type));
  }

  if(distance.upper > width)
  {
    if(value.lower == 0 && value.upper == 0)
      results.push_back(tvt{false});
    else if(value.lower > 0 || value.upper < 0)
      results.push_back(tvt{true});
    else
      results.push_back(tvt::unknown());
  }

  return combine(results);
}
} // namespace

tvt evaluate_binary_overflow(
  const irep_idt &overflow_id,
  const typet &lhs_type,
  const integer_intervalt &lhs,
  const typet &rhs_type,
  const integer_intervalt &rhs)
{
  const auto a = bounds(lhs_type, lhs);
  const auto b = bounds(rhs_type, rhs);
  if(!a.has_value() || !b.has_value())
    return tvt::unknown();

  if(overflow_id == ID_overflow_shl)
    return shl_overflow(lhs_type, *a, *b);

  // the remaining predicates require operands of the same type
  if(lhs_type != rhs_type)
    return tvt::unknown();

  if(overflow_id == ID_overflow_plus)
    return not_representable(
      {a->lower + b->lower, a->upper + b->upper}, lhs_type);
  else if(overflow_id == ID_overflow_minus)
    return not_representable(
      {a->lower - b->upper, a->upper - b->lower}, lhs_type);
  else if(overflow_id == ID_overflow_div)
  {
    // only the division of the smallest signed value by -1 overflows
    if(lhs_type.id() != ID_signedbv)
      return tvt{false};

    const mp_integer smallest = to_signedbv_type(lhs_type).smallest();
    if(a->lower != smallest || b->lower > -1 || b->upper < -1)
      return tvt{false};
    else if(a->upper == smallest && b->lower == -1 && b->upper == -1)
      return tvt{true};
    else
      return tvt::unknown();
  }
  else if(overflow_id == ID_overflow_mult)
  {
    return not_representable(
      hull(
        {a->lower * b->lower,
         a->lower * b->upper,
         a->upper * b->lower,
         a->upper * b->upper}),
      lhs_type);
  }
  else
    return tvt::unknown();
}

tvt evaluate_unary_minus_overflow(
  const typet &type,
  const integer_intervalt &op)
{
  const auto a = bounds(type, op);
  if(!a.has_value())
    return tvt::unknown();

  return not_representable({-a->upper, -a->lower}, type);
}
