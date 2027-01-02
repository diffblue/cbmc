/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/byte_operators.h>
#include <util/invariant.h>
#include <util/range.h>
#include <util/ssa_expr.h>
#include <util/std_expr.h>

#include "boolbv.h"

/// A byte extract at offset zero that yields an array of the same element type
/// as the array it extracts from only changes the size expression of the array
/// type. make_array_equality generates such byte extracts for arrays whose
/// types differ in their size expressions only, e.g., two variable-length
/// arrays. The array decision procedure relates the elements of a typecast to
/// those of its operand at the same indices, whereas lowering the byte extract
/// would yield an array comprehension that composes each element of bytes read
/// at computed indices of the operand.
/// \param expr: An array-typed expression
/// \return A typecast of the operand of \p expr if \p expr is such a byte
///   extract, else \p expr.
static exprt array_byte_extract_to_typecast(const exprt &expr)
{
  if(!can_cast_expr<byte_extract_exprt>(expr))
    return expr;

  const byte_extract_exprt &byte_extract = to_byte_extract_expr(expr);
  if(
    byte_extract.offset() != 0 || byte_extract.op().type().id() != ID_array ||
    to_array_type(byte_extract.op().type()).element_type() !=
      to_array_type(byte_extract.type()).element_type())
  {
    return expr;
  }

  return typecast_exprt{byte_extract.op(), byte_extract.type()};
}

/// \return True if \p lhs and \p rhs are SSA versions of the same object,
///   or of the same field of an object, such as the read and the write that
///   a read-from constraint of the memory model equates.
static bool versions_of_one_object(const exprt &lhs, const exprt &rhs)
{
  if(!is_ssa_expr(lhs) || !is_ssa_expr(rhs))
    return false;

  ssa_exprt lhs_l1 = to_ssa_expr(lhs);
  lhs_l1.remove_level_2();
  ssa_exprt rhs_l1 = to_ssa_expr(rhs);
  rhs_l1.remove_level_2();
  return lhs_l1 == rhs_l1;
}

literalt boolbvt::convert_equality(const equal_exprt &expr)
{
  const bool equality_types_match = expr.lhs().type() == expr.rhs().type();
  DATA_INVARIANT_WITH_DIAGNOSTICS(
    equality_types_match,
    "types of expressions on each side of equality should match",
    irep_pretty_diagnosticst{expr.lhs()},
    irep_pretty_diagnosticst{expr.rhs()});

  // see if it is an unbounded array
  if(is_unbounded_array(expr.lhs().type()))
  {
    // Two array literals, such as those of arrays that field sensitivity
    // divides into their elements, are equal when their operands are. The
    // array theory would compare them only at the indices of their class,
    // which need not include those of the operands: an equality of the
    // literals that holds would then imply nothing about the operands.
    if(
      expr.lhs().id() == ID_array && expr.rhs().id() == ID_array &&
      expr.lhs().operands().size() == expr.rhs().operands().size())
    {
      exprt::operandst equalities;
      equalities.reserve(expr.lhs().operands().size());
      for(const auto &operands :
          make_range(expr.lhs().operands()).zip(expr.rhs().operands()))
      {
        equalities.push_back(equal_exprt{operands.first, operands.second});
      }
      return convert(conjunction(std::move(equalities)));
    }

    const equal_exprt retyped{
      array_byte_extract_to_typecast(expr.lhs()),
      array_byte_extract_to_typecast(expr.rhs())};

    // flatten byte_update/byte_extract operators if needed
    const equal_exprt lowered =
      has_byte_operator(retyped)
        ? to_equal_expr(lower_byte_operators(retyped, ns))
        : retyped;

    // Equalities of (nested) arrays in constraints of the array decision
    // procedure compare all elements, as do those that occur positively and
    // equate two versions of one object, as the memory model's read-from
    // constraints do: like the equalities of assignments, these define one
    // array in terms of another one. Equalities of an array with itself,
    // which are used to ensure arrays are known to the decision procedure,
    // trivially hold. We cannot compare elements that do not have a fixed
    // width.
    const bool positive = positive_array_equalities.count(expr) != 0;
    if(
      converting_array_constraints || lowered.lhs() == lowered.rhs() ||
      (positive && versions_of_one_object(lowered.lhs(), lowered.rhs())) ||
      !bv_width
         .get_width_opt(to_array_type(lowered.lhs().type()).element_type())
         .has_value())
    {
      return record_array_equality(lowered);
    }

    return convert_unbounded_array_equality(lowered, !positive);
  }

  const bvt &lhs_bv = convert_bv(expr.lhs());
  const bvt &rhs_bv = convert_bv(expr.rhs());

  DATA_INVARIANT_WITH_DIAGNOSTICS(
    lhs_bv.size() == rhs_bv.size(),
    "sizes of lhs and rhs bitvectors should match",
    irep_pretty_diagnosticst{expr.lhs()},
    "lhs size: " + std::to_string(lhs_bv.size()),
    irep_pretty_diagnosticst{expr.rhs()},
    "rhs size: " + std::to_string(rhs_bv.size()));

  if(lhs_bv.empty())
  {
    // An empty bit-vector comparison. It's not clear
    // what this is meant to say.
    return prop.new_variable();
  }

  return bv_utils.equal(lhs_bv, rhs_bv);
}

literalt boolbvt::convert_verilog_case_equality(
  const binary_relation_exprt &expr)
{
  // This is 4-valued comparison, i.e., z===z, x===x etc.
  // The result is always Boolean.

  DATA_INVARIANT_WITH_DIAGNOSTICS(
    expr.lhs().type() == expr.rhs().type(),
    "lhs and rhs types should match in verilog_case_equality",
    irep_pretty_diagnosticst{expr.lhs()},
    irep_pretty_diagnosticst{expr.rhs()});

  const bvt &lhs_bv = convert_bv(expr.lhs());
  const bvt &rhs_bv = convert_bv(expr.rhs());

  DATA_INVARIANT_WITH_DIAGNOSTICS(
    lhs_bv.size() == rhs_bv.size(),
    "bitvector arguments to verilog_case_equality should have the same size",
    irep_pretty_diagnosticst{expr.lhs()},
    "lhs size: " + std::to_string(lhs_bv.size()),
    irep_pretty_diagnosticst{expr.rhs()},
    "rhs size: " + std::to_string(rhs_bv.size()));

  if(expr.id()==ID_verilog_case_inequality)
    return !bv_utils.equal(lhs_bv, rhs_bv);
  else
    return bv_utils.equal(lhs_bv, rhs_bv);
}

literalt boolbvt::convert_unbounded_array_equality(
  const equal_exprt &expr,
  bool witness_of_difference)
{
  const array_typet &array_type = to_array_type(expr.lhs().type());
  const exprt &size = array_type.size();
  // Arrays of infinite size, as used by the SMT2 front end, have the type of
  // their size as index type.
  const typet index_type =
    size.id() == ID_infinity ? size.type() : array_type.index_type();
  const std::string suffix = std::to_string(array_equality_counter++);

  // Elements at indices beyond the size of the array are irrelevant. Compare
  // rhs to lhs with all those elements replaced by the ones of rhs.
  exprt lhs = expr.lhs();
  if(size.is_not_nil() && size.id() != ID_infinity)
  {
    const symbol_exprt index{
      "boolbvt::array_equality_index$" + suffix, index_type};
    exprt in_bounds = binary_relation_exprt{
      index, ID_lt, typecast_exprt::conditional_cast(size, index_type)};
    if(index_type.id() == ID_signedbv)
    {
      in_bounds = and_exprt{
        binary_relation_exprt{index, ID_ge, from_integer(0, index_type)},
        std::move(in_bounds)};
    }
    lhs = array_comprehension_exprt{
      index,
      if_exprt{
        std::move(in_bounds),
        index_exprt{expr.lhs(), index},
        index_exprt{expr.rhs(), index}},
      array_type};
  }

  const literalt equal = record_array_equality(equal_exprt{lhs, expr.rhs()});

  // The array decision procedure compares lhs and rhs at the indices used with
  // arrays in their equivalence class. The array comprehension lhs does not
  // make expr.lhs() part of this class, so add expr.lhs() to compare elements
  // at the indices at which expr.lhs() is read. Without this, those indices
  // would not be compared unless rhs shares a class with an array read at the
  // same indices, which is not the case when, e.g., rhs is an array
  // comprehension or an array of constant size.
  if(lhs != expr.lhs())
  {
    arrays.make_union(lhs, expr.lhs());
    collect_arrays(expr.lhs());
  }

  if(!witness_of_difference)
    return equal;

  // The array decision procedure only adds constraints of the form
  // equal ==> lhs[i] = rhs[i]. If the arrays are not equal, there must be an
  // index at which their elements differ.
  const symbol_exprt witness{
    "boolbvt::array_equality_witness$" + suffix, index_type};
  const literalt differ = convert(notequal_exprt{
    index_exprt{lhs, witness}, index_exprt{expr.rhs(), witness}});
  prop.lcnf(equal, differ);

  return equal;
}
