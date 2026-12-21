/*******************************************************************\

Module: ANSI-C Language Type Checking: compile-time queries

Author: Michael Tautschnig, tautschn@amazon.com

\*******************************************************************/

/// \file
/// ANSI-C Language Type Checking: `__builtin_constant_p` (GCC manual, "Other
/// Built-in Functions Provided by GCC"), which asks whether the compiler knows
/// an expression to be a constant at compile time.
///
/// The answers of GCC and Clang depend on the compiler version and on the
/// optimisation level, where the optimisers learn more than the front end
/// does (the argument of an inlined function).  The result of
/// `__builtin_constant_p(e)` is therefore an integer constant: the answer of
/// the front end of the compiler that the configuration selects
/// (builtin_constant_pt, modelled after gcc 13 and clang 18 without
/// optimisation), which constant expressions need.  Outside constant
/// expressions the answer is exact only where all compilers agree
/// (builtin_constant_p_answer).  Elsewhere the constant carries, in the
/// comment ID_C_run_time_value, a nondeterministic choice of 0 or 1, which
/// goto conversion substitutes for it (except in the body of a quantifier,
/// which keeps the front end's answer).  Each evaluation makes a choice of
/// its own: two iterations of a loop may see different answers.  This means
/// that a program may take a branch that no compiler takes for the same
/// input (`__builtin_constant_p(n) ? table[n] : f(n)` with n unknown): a
/// compiler may answer 1 for n where it knows n, and CBMC does not track
/// which arguments a compiler knows.
///
/// Constant expressions use the front end's answer (strip_run_time_values):
/// array sizes, enumerators, bit-field widths, case labels and static
/// assertions, as do contracts, which no compiler translates.  The constant
/// expressions that are kept for run time use it where CBMC's model of the
/// front end is certain (strip_certain_run_time_values): initializers of
/// objects of static storage duration and, in C++, initializers that are
/// constant-evaluated.  In the GCC flavour, the size of an array that is
/// evaluated at run time and that depends on an answer that GCC leaves to its
/// optimiser makes a variable-length array (typecheck_array_type), as GCC
/// folds `__builtin_constant_p` of a non-constant only after inlining.

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/expr_util.h>
#include <util/ieee_float.h>
#include <util/pointer_expr.h>
#include <util/simplify_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/string_constant.h>

#include "c_typecheck_base.h"
#include "gcc_conditional_expression.h"

#include <algorithm>
#include <cctype>
#include <functional>
#include <set>
#include <unordered_map>

namespace
{
/// A string constant: an array of characters, or of wide characters, which
/// is a string literal or the value of `__func__`, `__FUNCTION__` or
/// `__PRETTY_FUNCTION__`.
bool is_string_constant(const exprt &e)
{
  return e.id() == ID_string_constant ||
         (e.id() == ID_array && e.get_bool(ID_C_string_constant));
}

/// A string literal (C11 6.4.5).  The front end makes `__func__` (C11
/// 6.4.2.2) and GCC's `__FUNCTION__` and `__PRETTY_FUNCTION__` string
/// constants, marked with ID_C_identifier, but they name const-qualified
/// arrays: GCC and Clang answer 0 for them as for other addresses of
/// objects, and treat a read of their characters as one of the characters of
/// a string literal.
bool is_string_literal(const exprt &e)
{
  return is_string_constant(e) && e.find(ID_C_identifier).is_nil();
}

/// Whether a conversion to \p type keeps the value of a pointer: a conversion
/// to a pointer type, or to an integer type of the width of a pointer.
bool keeps_pointer_value(const typet &type)
{
  return type.id() == ID_pointer ||
         ((type.id() == ID_signedbv || type.id() == ID_unsignedbv) &&
          to_bitvector_type(type).get_width() == config.ansi_c.pointer_width);
}

/// The string constant whose first character \p e is the address of,
/// possibly converted to types that keep the value of the pointer
/// (keeps_pointer_value), or nullptr.  `(long)"abc"` is such an address,
/// `(int)"abc"` on a 64-bit target and `(double)(long)"abc"` are not.
const exprt *string_start(const exprt &e, const namespacet &ns)
{
  const exprt *pointer = &e;
  while(pointer->id() == ID_typecast && keeps_pointer_value(pointer->type()))
    pointer = &to_typecast_expr(*pointer).op();
  if(pointer->id() != ID_address_of)
    return nullptr;
  const exprt &object = to_address_of_expr(*pointer).object();
  if(is_string_constant(object))
    return &object;
  if(
    object.id() == ID_index &&
    is_string_constant(to_index_expr(object).array()) &&
    simplify_expr(to_index_expr(object).index(), ns) == 0)
  {
    return &to_index_expr(object).array();
  }
  return nullptr;
}

/// The address of the first character of a string literal (string_start),
/// which GCC and Clang treat as a constant.
bool is_string_start(const exprt &e, const namespacet &ns)
{
  const exprt *string = string_start(e, ns);
  return string != nullptr && is_string_literal(*string);
}

/// Whether \p type is const-qualified and not volatile; an array type is
/// when its element type is.
bool is_const_qualified(const typet &type)
{
  if(type.id() == ID_array)
    return is_const_qualified(to_array_type(type).element_type());
  return type.get_bool(ID_C_constant) && !type.get_bool(ID_C_volatile);
}

/// The value of \p e if it names a C++ variable that is usable in constant
/// expressions: one of a potentially-constant type
/// (c_typecheck_baset::is_potentially_constant_type) that a constant
/// initializes (N5008 [expr.const]/3).
std::optional<exprt>
cpp_constant_value(const symbol_exprt &e, const namespacet &ns)
{
  const symbolt *symbol = nullptr;
  if(
    ns.lookup(e.identifier(), symbol) || symbol->mode != ID_cpp ||
    !c_typecheck_baset::is_potentially_constant_type(symbol->type))
  {
    return {};
  }
  // an answer of __builtin_constant_p in the initializer that may differ at
  // run time makes the value unknown
  if(c_typecheck_baset::has_run_time_value(symbol->value))
    return {};
  exprt value = simplify_expr(symbol->value, ns);
  if(!value.is_constant())
    return {};
  return typecast_exprt::conditional_cast(value, e.type());
}

/// A read of a volatile object: of a variable, a dereference, an element or
/// a member.
bool is_volatile_read(const exprt &e)
{
  return (e.id() == ID_symbol || e.id() == ID_dereference ||
          e.id() == ID_index || e.id() == ID_member) &&
         e.type().get_bool(ID_C_volatile);
}

/// A constant value: a constant, an infinity, or a complex number of
/// constants.
bool is_constant_value(const exprt &e)
{
  if(e.is_constant() || e.id() == ID_infinity)
    return true;
  return e.id() == ID_complex && e.operands().size() == 2 &&
         to_binary_expr(e).op0().is_constant() &&
         to_binary_expr(e).op1().is_constant();
}

/// Whether the floating-point operation \p e, whose operands are constants,
/// raises an exception: a division by zero, a NaN result of operands that are
/// not NaN, an infinite result of finite operands, or an ordered comparison
/// with a NaN.  With -ftrapping-math, its default, GCC does not fold these
/// (const_binop and fold_relational_const in fold-const.cc), so that
/// `__builtin_constant_p(1.0 / 0.0)` is 0 without optimisation.
bool raises_floating_point_exception(const exprt &e, const namespacet &ns)
{
  if(e.operands().size() != 2)
    return false;
  const exprt &op0 = to_binary_expr(e).op0();
  const exprt &op1 = to_binary_expr(e).op1();
  if(
    op0.type().id() != ID_floatbv || op1.type().id() != ID_floatbv ||
    !op0.is_constant() || !op1.is_constant())
  {
    return false;
  }
  const ieee_float_valuet value0{to_constant_expr(op0)};
  const ieee_float_valuet value1{to_constant_expr(op1)};
  if(e.id() == ID_lt || e.id() == ID_le || e.id() == ID_gt || e.id() == ID_ge)
    return value0.is_NaN() || value1.is_NaN();
  if(
    e.id() != ID_plus && e.id() != ID_minus && e.id() != ID_mult &&
    e.id() != ID_div)
  {
    return false;
  }
  if(e.id() == ID_div && value1.is_zero())
    return true;
  exprt result = e;
  c_typecheck_baset::add_rounding_mode(result);
  simplify(result, ns);
  if(!result.is_constant())
    return false;
  const ieee_float_valuet value{to_constant_expr(result)};
  return (value.is_NaN() && !value0.is_NaN() && !value1.is_NaN()) ||
         (value.is_infinity() && !value0.is_infinity() &&
          !value1.is_infinity());
}

/// The side effects that an expression may have, ordered by strength.
enum class side_effectt
{
  /// none
  NONE,
  /// a side effect that a compiler may fold or discard: a call of a named
  /// function (is_foldable_callee) or a statement expression, which a
  /// compiler may fold when the function is const or pure, or a built-in
  /// (CBMC's front end makes `sizeof(int[j])` a statement expression as well,
  /// which clang folds when it knows j), or a side effect in an operand that
  /// a compiler discards when it knows the value of a condition
  MAYBE,
  /// an assignment, an increment, a volatile read, a call through a pointer
  /// that is not const-qualified, ..., which is evaluated
  OTHER
};

/// The value of a condition, if it is known.
using known_conditiont = std::function<std::optional<bool>(const exprt &)>;

/// A variable that is not const-qualified: no compiler knows its value when
/// it decides __builtin_constant_p.
bool is_unknown_variable(const exprt &e)
{
  return e.id() == ID_symbol && e.type().id() != ID_code &&
         !is_const_qualified(e.type());
}

/// The range of the values of the integer type \p type, if it is a
/// bit-vector integer or a Boolean type.
std::optional<std::pair<mp_integer, mp_integer>>
integer_range(const typet &type)
{
  if(type.id() == ID_bool || type.id() == ID_c_bool)
    return std::pair<mp_integer, mp_integer>{0, 1};
  if(const auto bv = type_try_dynamic_cast<integer_bitvector_typet>(type))
    return std::pair<mp_integer, mp_integer>{bv->smallest(), bv->largest()};
  return {};
}

/// The range of the values that \p e may have, if it is an integer variable
/// whose value is unknown (is_unknown_variable), possibly converted: the
/// range of the type of the variable, or that of the type of a conversion
/// that does not include it, as such a conversion wraps around.
std::optional<std::pair<mp_integer, mp_integer>>
unknown_variable_range(const exprt &e)
{
  if(e.id() == ID_typecast)
  {
    const auto source = unknown_variable_range(to_typecast_expr(e).op());
    const auto target = integer_range(e.type());
    if(!source.has_value() || !target.has_value())
      return {};
    if(source->first >= target->first && source->second <= target->second)
      return source;
    return target;
  }
  if(is_unknown_variable(e))
    return integer_range(e.type());
  return {};
}

/// Whether no compiler knows the value of the condition \p condition when it
/// decides __builtin_constant_p: a variable that is not const-qualified,
/// possibly negated or compared with a constant.  GCC folds a comparison that
/// the range of the type of an integer variable decides (`uc == 300` and
/// `uc < 300` for an unsigned char uc), so that it is unknown only if both
/// outcomes are possible in that range.
bool is_unknown_condition(const exprt &condition)
{
  const exprt &c = skip_typecast(condition);
  if(c.id() == ID_not)
    return is_unknown_condition(to_not_expr(c).op());
  if(
    c.id() == ID_equal || c.id() == ID_notequal || c.id() == ID_lt ||
    c.id() == ID_le || c.id() == ID_gt || c.id() == ID_ge)
  {
    const exprt &op0 = to_binary_expr(c).op0();
    const exprt &op1 = to_binary_expr(c).op1();
    // the comparison as `variable relation constant'
    const bool constant_right = op1.is_constant();
    const exprt &constant = constant_right ? op1 : op0;
    const exprt &variable = constant_right ? op0 : op1;
    if(!constant.is_constant())
      return false;
    irep_idt relation = c.id();
    if(!constant_right)
    {
      if(relation == ID_lt)
        relation = ID_gt;
      else if(relation == ID_le)
        relation = ID_ge;
      else if(relation == ID_gt)
        relation = ID_lt;
      else if(relation == ID_ge)
        relation = ID_le;
    }
    const auto range = unknown_variable_range(variable);
    const auto k = numeric_cast<mp_integer>(constant);
    if(!range.has_value() || !k.has_value())
    {
      // a pointer or floating-point variable compared for equality
      return (relation == ID_equal || relation == ID_notequal) &&
             is_unknown_variable(skip_typecast(variable));
    }
    const mp_integer &min = range->first;
    const mp_integer &max = range->second;
    // whether the relation holds for some, and fails for other values
    if(relation == ID_equal || relation == ID_notequal)
      return min <= *k && *k <= max && min < max;
    if(relation == ID_lt)
      return min < *k && *k <= max;
    if(relation == ID_le)
      return min <= *k && *k < max;
    if(relation == ID_gt)
      return min <= *k && *k < max;
    return min < *k && *k <= max;
  }
  return is_unknown_variable(c);
}

/// Whether a compiler may fold a call of \p function: a named function,
/// also called as `(*f)()` or `(&f)()`, or a call through a const-qualified
/// function pointer that the address of a function initializes, which GCC
/// with optimisation folds for a const function.
bool is_foldable_callee(const exprt &function, const namespacet &ns)
{
  const exprt *callee = &skip_typecast(function);
  while(callee->id() == ID_dereference)
  {
    const exprt &pointer =
      skip_typecast(to_dereference_expr(*callee).pointer());
    if(pointer.id() == ID_address_of)
      callee = &skip_typecast(to_address_of_expr(pointer).object());
    else if(pointer.id() == ID_symbol)
    {
      const symbolt *symbol = nullptr;
      if(
        ns.lookup(to_symbol_expr(pointer).identifier(), symbol) ||
        !is_const_qualified(symbol->type))
      {
        return false;
      }
      const exprt &value = skip_typecast(symbol->value);
      return value.id() == ID_address_of &&
             to_address_of_expr(value).object().id() == ID_symbol &&
             to_address_of_expr(value).object().type().id() == ID_code;
    }
    else
      return false;
  }
  return callee->id() == ID_symbol;
}

/// The strongest side effect that \p e has in an operand that is evaluated:
/// the operands that a known condition of `?:`, `&&` and `||` discards are
/// not.  With \p may_discard, a side effect in an operand that a condition
/// discards, whose value \p known_condition does not know, is one that a
/// compiler may discard (side_effectt::MAYBE): GCC with optimisation and
/// Clang know the values of const-qualified objects, GCC uses algebraic
/// identities (`j * 0`).  \p read says whether the value of \p e is read (it
/// is not for the operand of `&`).  The known condition is only asked for
/// where it matters.  The results of nested compile-time queries are
/// constants, which have no side effects.  \p ns resolves the function
/// pointers of calls (is_foldable_callee).
side_effectt evaluated_side_effect(
  const exprt &e,
  bool read,
  const known_conditiont &known_condition,
  bool may_discard,
  const namespacet &ns)
{
  auto effect_of = [&](const exprt &op, bool read_op = true)
  {
    return evaluated_side_effect(op, read_op, known_condition, may_discard, ns);
  };

  auto strongest = [&](const exprt::operandst &operands, bool read_operands)
  {
    side_effectt result = side_effectt::NONE;
    for(const auto &op : operands)
      result = std::max(result, effect_of(op, read_operands));
    return result;
  };

  // the side effect of an operand that \p condition, whose value is not
  // known, may discard
  auto discardable = [may_discard](side_effectt effect, const exprt &condition)
  {
    return may_discard && !is_unknown_condition(condition)
             ? std::min(effect, side_effectt::MAYBE)
             : effect;
  };

  if(e.id() == ID_side_effect)
  {
    const irep_idt &statement = to_side_effect_expr(e).get_statement();
    if(statement == ID_function_call)
    {
      const auto &call = to_side_effect_expr_function_call(e);
      if(!is_foldable_callee(call.function(), ns))
        return side_effectt::OTHER;
      return std::max(side_effectt::MAYBE, strongest(call.arguments(), true));
    }
    if(statement == ID_statement_expression)
      return std::max(side_effectt::MAYBE, strongest(e.operands(), true));
    return side_effectt::OTHER;
  }

  if(read && is_volatile_read(e))
    return side_effectt::OTHER;

  if(e.id() == ID_if)
  {
    const if_exprt &if_expr = to_if_expr(e);
    const side_effectt condition_effect = effect_of(if_expr.cond());
    const side_effectt true_effect = effect_of(if_expr.true_case());
    const side_effectt false_effect = effect_of(if_expr.false_case());
    if(
      true_effect == false_effect ||
      std::max(true_effect, false_effect) <= condition_effect)
    {
      return std::max(condition_effect, true_effect);
    }
    if(const auto condition = known_condition(if_expr.cond()))
      return std::max(
        condition_effect, *condition ? true_effect : false_effect);
    // one of the operands is evaluated
    return std::max(
      {condition_effect,
       std::min(true_effect, false_effect),
       discardable(std::max(true_effect, false_effect), if_expr.cond())});
  }

  if(e.id() == ID_and || e.id() == ID_or)
  {
    // `0 && x' and `1 || x' do not evaluate x
    const auto &operands = e.operands();
    side_effectt result = side_effectt::NONE;
    // the operands before `checked' do not short-circuit, and one of them
    // may be known to a compiler if `maybe_known' is set
    std::size_t checked = 0;
    bool maybe_known = false;
    for(std::size_t i = 0; i < operands.size(); ++i)
    {
      side_effectt effect = effect_of(operands[i]);
      if(effect <= result)
        continue;
      for(; checked < i; ++checked)
      {
        const auto value = known_condition(operands[checked]);
        if(!value.has_value())
          maybe_known |= !is_unknown_condition(operands[checked]);
        else if(*value == (e.id() == ID_or))
          return result;
      }
      if(may_discard && maybe_known)
        effect = std::min(effect, side_effectt::MAYBE);
      result = std::max(result, effect);
    }
    return result;
  }

  return strongest(e.operands(), e.id() != ID_address_of);
}

/// Decides `__builtin_constant_p(e)` for the front end of the compiler that
/// the configuration selects.  GCC answers 1 when its front end folds e to a
/// constant, with algebraic identities (`j * 0` is constant) but without the
/// values of const-qualified objects, and without the floating-point
/// operations that raise an exception (`1.0 / 0.0`); CBMC approximates GCC's
/// folding by its own simplifier, which folds less in some cases
/// (`j + 1 > j`, `u & ~u`, products of complex numbers) and more in others
/// (`&sv != &j`).  Clang answers 1 when its constant evaluator can evaluate
/// e: it uses the values of const-qualified objects with constant
/// initializers, but no algebraic identities (`j * 0` is not constant).
/// Both answer 0 when e has a side effect in an operand that is evaluated,
/// which includes calls (CBMC does not fold calls of built-in or const
/// functions, which the compilers may answer 1 for), and for a pointer that
/// is neither a constant address (a null pointer plus a constant) nor the
/// address of the first character of a string literal.
///
/// make_constant decides whether an expression is a constant expression with
/// is_compile_time_constantt (c_typecheck_expr.cpp), after simplification.
/// That class accepts any expression that the simplifier folds and the
/// addresses of objects of static storage duration, as C11 6.6p9 does for
/// address constants.  It cannot answer `__builtin_constant_p`: neither
/// compiler answers 1 for the address of an object (`&sv`), and the answer
/// depends on what the front end of the selected compiler folds.
class builtin_constant_pt
{
public:
  builtin_constant_pt(const namespacet &ns, bool clang) : ns(ns), clang(clang)
  {
  }

  bool operator()(const exprt &e) const
  {
    if(
      evaluated_side_effect(
        e,
        true,
        [this](const exprt &condition)
        { return constant_condition(condition); },
        false,
        ns) != side_effectt::NONE)
    {
      return false;
    }

    if(
      e.type().id() == ID_struct || e.type().id() == ID_struct_tag ||
      e.type().id() == ID_union || e.type().id() == ID_union_tag)
    {
      return false;
    }

    // an array that has not decayed to a pointer: of the arrays, only string
    // literals are constants (but not `__func__`)
    if(e.type().id() == ID_array)
      return is_string_literal(e);

    std::optional<exprt> evaluated;
    if(clang)
    {
      evaluated = evaluate(e);
      if(!evaluated.has_value())
        return false;
    }

    if(!clang && has_unfolded_subexpression(e))
      return false;

    exprt simplified = e;
    if(!clang)
      substitute_cpp_constants(simplified);
    c_typecheck_baset::add_rounding_mode(simplified);
    simplify(simplified, ns);

    if(e.type().id() == ID_pointer)
      return is_constant_pointer(simplified);

    // the address of the first character of a string literal converted to an
    // integer that keeps it (`(long)"abc"`) is a constant, other conversions
    // of addresses are not (`(int)"abc"`)
    if(clang)
    {
      return is_string_start(*evaluated, ns) ||
             !has_subexpr(*evaluated, ID_address_of);
    }
    return is_constant_value(simplified) || is_string_start(simplified, ns);
  }

private:
  const namespacet &ns;
  const bool clang;
  /// The values of the const-qualified objects that evaluate() has read, so
  /// that each initializer is evaluated once (a chain of initializers that
  /// each name the previous object twice would otherwise take time
  /// exponential in its length).  An object whose initializer is being
  /// evaluated has no value yet, so that an initializer that names its own
  /// object (`const int x = x;`) has no value either.
  mutable std::unordered_map<irep_idt, std::optional<exprt>> object_values;

  /// A constant address: a constant, or a null pointer constant plus or
  /// minus constants.
  static bool is_constant_address(const exprt &e)
  {
    if(e.is_constant())
      return true;
    if(e.id() == ID_typecast)
      return to_typecast_expr(e).op().is_constant();
    if(e.id() == ID_plus || e.id() == ID_minus)
    {
      return std::all_of(
        e.operands().begin(),
        e.operands().end(),
        [](const exprt &op)
        {
          return op.type().id() == ID_pointer ? is_constant_address(op)
                                              : op.is_constant();
        });
    }
    return false;
  }

  /// A constant pointer value: a constant address, or the address of the
  /// first character of a string literal (but not of the others).
  bool is_constant_pointer(const exprt &e) const
  {
    return is_constant_address(e) || is_string_start(e, ns);
  }

  /// The value of the condition \p condition if the compiler knows it.
  std::optional<bool> constant_condition(const exprt &condition) const
  {
    const std::optional<exprt> value =
      clang ? evaluate(condition)
            : std::optional<exprt>{simplify_expr(condition, ns)};
    if(!value.has_value() || !value->is_constant())
      return {};
    return *value != 0 && *value != false;
  }

  /// Whether \p e has a subexpression that GCC does not fold without
  /// optimisation: a compound literal, which is an object, a read of a
  /// character of a string literal, or a floating-point operation on
  /// constants that raises an exception (raises_floating_point_exception).
  /// The operands below `&` (`&"abc"[0]` reads nothing) and those that a
  /// constant condition of `?:`, `&&` or `||` discards do not matter.
  bool has_unfolded_subexpression(const exprt &e) const
  {
    std::optional<exprt> value;
    return has_unfolded_subexpression(e, value);
  }

  /// As above; \p value is set to the constant to which \p e folds when its
  /// operands are constants, computed bottom-up once.
  bool
  has_unfolded_subexpression(const exprt &e, std::optional<exprt> &value) const
  {
    value.reset();

    if(e.is_constant())
    {
      value = e;
      return false;
    }

    if(e.id() == ID_address_of)
      return false;

    if(
      e.id() == ID_compound_literal ||
      (e.id() == ID_index && is_string_constant(to_index_expr(e).array())) ||
      (e.id() == ID_dereference &&
       string_start(to_dereference_expr(e).pointer(), ns) != nullptr))
    {
      return true;
    }

    auto has_unfolded = [this](const exprt &op)
    { return has_unfolded_subexpression(op); };

    // the condition is asked for only where it matters
    if(e.id() == ID_if)
    {
      const if_exprt &if_expr = to_if_expr(e);
      if(has_unfolded(if_expr.cond()))
        return true;
      const bool true_case = has_unfolded(if_expr.true_case());
      const bool false_case = has_unfolded(if_expr.false_case());
      if(true_case == false_case)
        return true_case;
      const auto condition = constant_condition(if_expr.cond());
      return !condition.has_value() || (*condition ? true_case : false_case);
    }

    if(e.id() == ID_and || e.id() == ID_or)
    {
      const auto &operands = e.operands();
      for(std::size_t i = 0; i < operands.size(); ++i)
      {
        if(!has_unfolded(operands[i]))
          continue;
        // `0 && x' and `1 || x' do not evaluate x
        for(std::size_t k = 0; k < i; ++k)
        {
          const auto condition = constant_condition(operands[k]);
          if(condition.has_value() && *condition == (e.id() == ID_or))
            return false;
        }
        return true;
      }
      return false;
    }

    exprt folded = e;
    bool constant_operands = !e.operands().empty();
    for(auto &op : folded.operands())
    {
      std::optional<exprt> op_value;
      if(has_unfolded_subexpression(op, op_value))
        return true;
      if(op_value.has_value())
        op = std::move(*op_value);
      else
        constant_operands = false;
    }
    if(!constant_operands)
      return false;
    if(raises_floating_point_exception(folded, ns))
      return true;
    c_typecheck_baset::add_rounding_mode(folded);
    simplify(folded, ns);
    if(folded.is_constant())
      value = std::move(folded);
    return false;
  }

  /// GCC folds the C++ variables that are usable in constant expressions:
  /// replace them in \p e by their values.
  void substitute_cpp_constants(exprt &e) const
  {
    if(e.id() == ID_address_of)
      return;
    if(e.id() == ID_symbol)
    {
      if(const auto value = cpp_constant_value(to_symbol_expr(e), ns))
        e = *value;
      return;
    }
    for(auto &op : e.operands())
      substitute_cpp_constants(op);
  }

  /// The value of \p e if Clang's constant evaluator can evaluate it,
  /// computed bottom-up.
  std::optional<exprt> evaluate(const exprt &e) const
  {
    if(e.is_constant() || e.id() == ID_infinity || is_string_constant(e))
      return e;

    if(e.id() == ID_symbol)
    {
      // the value of a const-qualified object with a constant initializer
      const symbolt *symbol = nullptr;
      const irep_idt &identifier = to_symbol_expr(e).identifier();
      if(
        ns.lookup(identifier, symbol) || symbol->type.id() == ID_code ||
        !is_const_qualified(symbol->type) || symbol->value.is_nil() ||
        symbol->value.id() == ID_nondet)
      {
        return {};
      }
      const auto entry = object_values.emplace(identifier, std::nullopt);
      if(!entry.second)
        return entry.first->second;
      auto result = evaluate(symbol->value);
      object_values[identifier] = result;
      return result;
    }

    if(e.id() == ID_address_of)
    {
      if(string_start(e, ns) != nullptr)
        return e;
      return {};
    }

    if(e.id() == ID_dereference)
    {
      if(string_start(to_dereference_expr(e).pointer(), ns) != nullptr)
        return simplify_expr(e, ns);
      return {};
    }

    if(e.id() == ID_if)
    {
      const if_exprt &if_expr = to_if_expr(e);
      const auto condition = constant_condition(if_expr.cond());
      if(!condition.has_value())
        return {};
      return evaluate(*condition ? if_expr.true_case() : if_expr.false_case());
    }

    if(e.id() == ID_and || e.id() == ID_or)
    {
      for(const auto &op : e.operands())
      {
        const auto value = constant_condition(op);
        if(!value.has_value())
          return {};
        if(*value == (e.id() == ID_or))
          return from_integer(*value ? 1 : 0, e.type());
      }
      return from_integer(e.id() == ID_and ? 1 : 0, e.type());
    }

    // the elements of an array compound literal are not constants, those of
    // a string literal and of a const-qualified array are
    if(e.id() == ID_index)
    {
      const index_exprt &index_expr = to_index_expr(e);
      if(index_expr.array().id() == ID_compound_literal)
        return {};
      auto array = evaluate(index_expr.array());
      auto index = evaluate(index_expr.index());
      if(!array.has_value() || !index.has_value())
        return {};
      exprt element = simplify_expr(
        index_exprt{std::move(*array), std::move(*index), e.type()}, ns);
      if(element.id() == ID_index)
        return {};
      return element;
    }

    // a comparison or difference of addresses
    if(
      e.operands().size() == 2 &&
      to_binary_expr(e).op0().type().id() == ID_pointer &&
      to_binary_expr(e).op1().type().id() == ID_pointer &&
      e.type().id() != ID_pointer)
    {
      exprt result = simplify_expr(e, ns);
      if(!result.is_constant())
        return {};
      return result;
    }

    if(
      e.id() == ID_side_effect || e.id() == ID_nondet_symbol ||
      e.operands().empty())
    {
      return {};
    }

    // all operands, also both operands of a comma, as `(j, 1)' is not a
    // constant
    exprt folded = e;
    for(auto &op : folded.operands())
    {
      auto value = evaluate(op);
      if(!value.has_value())
        return {};
      op = std::move(*value);
    }

    // an integer division by zero cannot be evaluated
    if(
      (e.id() == ID_div || e.id() == ID_mod) &&
      (e.type().id() == ID_signedbv || e.type().id() == ID_unsignedbv) &&
      to_binary_expr(folded).op1() == 0)
    {
      return {};
    }

    c_typecheck_baset::add_rounding_mode(folded);
    simplify(folded, ns);
    return folded;
  }
};

/// Constant expressions of C (C11 6.6) or C++ (N5008 [expr.const]) whose
/// evaluation is defined: no division by zero, overflow, shift beyond the
/// width or out-of-range conversion of a floating-point value to an integer,
/// and no floating-point operation that raises an exception
/// (raises_floating_point_exception), which GCC does not fold.  Every
/// compiler evaluates these at compile time, so __builtin_constant_p answers
/// 1.  String literals (more precisely the address of their first
/// character) and the results of __builtin_constant_p, which are compile-time
/// constants, count as well.  The operand that a known condition of `?:`,
/// `&&` or `||` discards does not matter: no compiler answers 0 for `0 && j`.
/// A result of __builtin_constant_p that may differ at run time (which
/// carries ID_C_run_time_value) is a constant, but its value is not known:
/// `__builtin_constant_p(__builtin_constant_p(j))` is 1, but GCC with
/// optimisation and Clang answer 0 for `__builtin_constant_p(
/// __builtin_constant_p(j) ? g : 1)` and GCC without optimisation 1, so that
/// such a result is not used as a condition or as an operand.
///
/// This class differs from is_compile_time_constantt (c_typecheck_expr.cpp),
/// which make_constant uses after simplification to decide whether an
/// expression is a constant expression: that class accepts what the
/// simplifier folds and the addresses of objects of static storage duration
/// (C11 6.6p9), whereas this class evaluates the operators of C11 6.6 itself,
/// rejects undefined evaluations, and accepts no address other than that of a
/// string literal, for which neither GCC nor Clang always answers 1.
class constant_expressiont
{
public:
  explicit constant_expressiont(const namespacet &ns) : ns(ns)
  {
  }

  bool operator()(const exprt &e) const
  {
    return is_run_time_answer(e) || value(e).has_value();
  }

  /// The value of the condition \p condition if it is a constant expression.
  std::optional<bool> known_condition(const exprt &condition) const
  {
    const auto v = value(condition);
    if(!v.has_value() || !v->is_constant())
      return {};
    return *v != 0 && *v != false;
  }

private:
  const namespacet &ns;

  static bool is_arithmetic(const typet &type)
  {
    return type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
           type.id() == ID_floatbv || type.id() == ID_c_bool ||
           type.id() == ID_bool || type.id() == ID_c_enum_tag ||
           type.id() == ID_c_enum || type.id() == ID_c_bit_field ||
           type.id() == ID_complex;
  }

  /// Whether \p e is a result of __builtin_constant_p that may differ at run
  /// time.
  static bool is_run_time_answer(const exprt &e)
  {
    return e.find(ID_C_run_time_value).is_not_nil();
  }

  /// The value of \p e if it is a constant expression whose evaluation is
  /// defined: a constant, or a string literal (or the address of its first
  /// character).  The operands are evaluated once, bottom-up.
  std::optional<exprt> value(const exprt &e) const
  {
    if(is_run_time_answer(e))
      return {};

    if(is_constant_value(e) || is_string_literal(e) || is_string_start(e, ns))
      return e;

    if(e.id() == ID_symbol)
      return cpp_constant_value(to_symbol_expr(e), ns);

    if(e.id() == ID_typecast)
      return typecast_value(to_typecast_expr(e));

    if(e.id() == ID_if)
    {
      const if_exprt &if_expr = to_if_expr(e);
      const auto condition = known_condition(if_expr.cond());
      if(!condition.has_value())
        return {};
      return value(*condition ? if_expr.true_case() : if_expr.false_case());
    }

    if(e.id() == ID_and || e.id() == ID_or)
    {
      for(const auto &op : e.operands())
      {
        const auto condition = known_condition(op);
        if(!condition.has_value())
          return {};
        if(*condition == (e.id() == ID_or))
          return constant_exprt{*condition ? ID_true : ID_false, e.type()};
      }
      return constant_exprt{e.id() == ID_and ? ID_true : ID_false, e.type()};
    }

    if(
      e.type().id() == ID_complex &&
      (e.id() == ID_unary_minus || e.id() == ID_plus || e.id() == ID_minus))
    {
      return complex_arithmetic_value(e);
    }

    // `__real__` and `__imag__`
    if(e.id() == ID_complex_real || e.id() == ID_complex_imag)
    {
      const auto v = value(to_unary_expr(e).op());
      if(!v.has_value() || v->id() != ID_complex)
        return {};
      return e.id() == ID_complex_real ? to_complex_expr(*v).real()
                                       : to_complex_expr(*v).imag();
    }

    if(
      e.id() == ID_unary_minus || e.id() == ID_unary_plus || e.id() == ID_not ||
      e.id() == ID_bitnot || e.id() == ID_plus || e.id() == ID_minus ||
      e.id() == ID_mult || e.id() == ID_div || e.id() == ID_mod ||
      e.id() == ID_shl || e.id() == ID_ashr || e.id() == ID_lshr ||
      e.id() == ID_bitand || e.id() == ID_bitor || e.id() == ID_bitxor ||
      e.id() == ID_equal || e.id() == ID_notequal ||
      e.id() == ID_ieee_float_equal || e.id() == ID_ieee_float_notequal ||
      e.id() == ID_lt || e.id() == ID_le || e.id() == ID_gt || e.id() == ID_ge)
    {
      if(e.operands().empty())
        return {};
      exprt folded = e;
      for(auto &op : folded.operands())
      {
        if(!is_arithmetic(op.type()))
          return {};
        auto v = value(op);
        if(!v.has_value())
          return {};
        op = std::move(*v);
      }
      if(!is_defined(folded))
        return {};
      c_typecheck_baset::add_rounding_mode(folded);
      simplify(folded, ns);
      if(!is_constant_value(folded))
        return {};
      return folded;
    }

    return {};
  }

  /// The value of a negation, sum or difference of complex numbers, which
  /// CBMC's simplifier does not fold: the values of the real and of the
  /// imaginary parts.  Products and quotients are not folded.
  std::optional<exprt> complex_arithmetic_value(const exprt &e) const
  {
    const complex_typet &type = to_complex_type(e.type());
    exprt real = e;
    exprt imag = e;
    real.type() = type.subtype();
    imag.type() = type.subtype();
    for(std::size_t i = 0; i < e.operands().size(); ++i)
    {
      const auto v = value(e.operands()[i]);
      if(!v.has_value() || v->id() != ID_complex || v->type() != type)
        return {};
      real.operands()[i] = to_complex_expr(*v).real();
      imag.operands()[i] = to_complex_expr(*v).imag();
    }
    auto real_value = value(real);
    auto imag_value = value(imag);
    if(!real_value.has_value() || !imag_value.has_value())
      return {};
    return complex_exprt{std::move(*real_value), std::move(*imag_value), type};
  }

  /// The value of a conversion from or to a complex type, which CBMC's
  /// simplifier does not fold: a real value becomes the real part, and the
  /// real part of a complex value becomes a real value.
  std::optional<exprt> complex_typecast_value(const typecast_exprt &e) const
  {
    const exprt &op = e.op();
    auto v = value(op);
    if(!v.has_value())
      return {};
    if(op.type().id() == ID_complex && v->id() != ID_complex)
      return {};
    exprt real = op.type().id() == ID_complex ? to_complex_expr(*v).real() : *v;
    if(e.type().id() != ID_complex)
      return typecast_value(typecast_exprt{std::move(real), e.type()});
    const complex_typet &type = to_complex_type(e.type());
    auto real_value =
      typecast_value(typecast_exprt{std::move(real), type.subtype()});
    auto imag_value = op.type().id() == ID_complex
                        ? typecast_value(typecast_exprt{
                            to_complex_expr(*v).imag(), type.subtype()})
                        : std::optional<exprt>{from_integer(0, type.subtype())};
    if(!real_value.has_value() || !imag_value.has_value())
      return {};
    return complex_exprt{std::move(*real_value), std::move(*imag_value), type};
  }

  /// The value of a conversion: of the address of a string literal to a
  /// Boolean, of a null pointer constant to a pointer, or of an arithmetic
  /// value to an arithmetic type, where a floating-point value must be in the
  /// range of an integer type (C11 6.3.1.4p1).
  std::optional<exprt> typecast_value(const typecast_exprt &e) const
  {
    const exprt &op = e.op();
    // the address of a string literal is not a null pointer
    if(
      (e.type().id() == ID_bool || e.type().id() == ID_c_bool) &&
      is_string_start(op, ns))
    {
      return from_integer(1, e.type());
    }
    if(e.type().id() == ID_pointer)
    {
      if(op.is_constant() && simplify_expr(op, ns) == 0)
        return e;
      return {};
    }
    if(!is_arithmetic(e.type()) || !is_arithmetic(op.type()))
      return {};
    if(e.type().id() == ID_complex || op.type().id() == ID_complex)
      return complex_typecast_value(e);
    auto v = value(op);
    if(!v.has_value())
      return {};
    if(
      op.type().id() == ID_floatbv &&
      (e.type().id() == ID_signedbv || e.type().id() == ID_unsignedbv ||
       e.type().id() == ID_c_bit_field || e.type().id() == ID_c_enum_tag))
    {
      if(!v->is_constant())
        return {};
      const ieee_float_valuet f{to_constant_expr(*v)};
      if(f.is_NaN() || f.is_infinity())
        return {};
      const mp_integer truncated = f.to_integer();
      const typet &target =
        e.type().id() == ID_c_enum_tag
          ? ns.follow_tag(to_c_enum_tag_type(e.type())).underlying_type()
          : e.type();
      const auto bv = type_try_dynamic_cast<integer_bitvector_typet>(target);
      if(
        bv == nullptr || truncated < bv->smallest() ||
        truncated > bv->largest())
      {
        return {};
      }
    }
    exprt folded = typecast_exprt{std::move(*v), e.type()};
    c_typecheck_baset::add_rounding_mode(folded);
    simplify(folded, ns);
    if(!is_constant_value(folded))
      return {};
    return folded;
  }

  /// Whether the evaluation of \p e, whose operands are constant values, is
  /// defined.
  bool is_defined(const exprt &e) const
  {
    if(raises_floating_point_exception(e, ns))
      return false;

    if(e.type().id() != ID_signedbv && e.type().id() != ID_unsignedbv)
      return true;

    std::vector<mp_integer> operands;
    for(const auto &op : e.operands())
    {
      const auto v = numeric_cast<mp_integer>(op);
      if(!v.has_value())
        return true;
      operands.push_back(*v);
    }

    const std::size_t width = to_bitvector_type(e.type()).get_width();
    if((e.id() == ID_div || e.id() == ID_mod) && operands.at(1) == 0)
      return false;
    if(e.id() == ID_shl || e.id() == ID_ashr || e.id() == ID_lshr)
    {
      if(operands.at(1) < 0 || operands.at(1) >= width)
        return false;
    }
    if(e.type().id() != ID_signedbv)
      return true;

    // the exact value of a signed operation must be representable
    std::optional<mp_integer> exact;
    if(e.id() == ID_plus && operands.size() == 2)
      exact = operands.at(0) + operands.at(1);
    else if(e.id() == ID_minus && operands.size() == 2)
      exact = operands.at(0) - operands.at(1);
    else if(e.id() == ID_mult && operands.size() == 2)
      exact = operands.at(0) * operands.at(1);
    else if(e.id() == ID_unary_minus)
      exact = -operands.at(0);
    else if(e.id() == ID_div || e.id() == ID_mod)
    {
      // the quotient must be representable for both (C11 6.5.5p6):
      // INT_MIN % -1 is undefined as INT_MIN / -1 is
      exact = operands.at(0) / operands.at(1);
    }
    else if(e.id() == ID_shl)
    {
      if(operands.at(0) < 0)
        return false;
      exact = operands.at(0) * power(2, operands.at(1));
    }
    if(!exact.has_value())
      return true;
    const signedbv_typet &type = to_signedbv_type(e.type());
    return *exact >= type.smallest() && *exact <= type.largest();
  }
};
} // namespace

/// Whether GCC and Clang both fold `__builtin_nan` (and its variants) with
/// the string \p payload: an empty string, or a decimal, octal or hexadecimal
/// number without a sign (GCC's real_nan and Clang's
/// StringRef::getAsInteger with radix 0).  Both leave a call for others such
/// as `"abc"` or `"1x"`; GCC also folds a sign or leading white space, and
/// Clang a binary number (`"0b1"`).
static bool is_nan_payload(const std::string &payload)
{
  if(payload.empty())
    return true;
  std::size_t start = 0;
  unsigned base = 10;
  if(payload[0] == '0')
  {
    const bool hexadecimal =
      payload.size() > 1 && (payload[1] == 'x' || payload[1] == 'X');
    base = hexadecimal ? 16 : 8;
    start = hexadecimal ? 2 : 1;
    if(hexadecimal && payload.size() == 2)
      return false;
  }
  return std::all_of(
    payload.begin() + start,
    payload.end(),
    [base](char c)
    {
      if(base == 16)
        return std::isxdigit(static_cast<unsigned char>(c)) != 0;
      return c >= '0' && c < static_cast<char>('0' + base);
    });
}

/// Replace the calls of `__builtin_nan("...")` and its variants in \p expr by
/// a NaN where both compilers fold them to constants: the argument is a
/// string literal with a payload that both accept (is_nan_payload).
static void fold_nan_builtins(exprt &expr, const namespacet &ns)
{
  for(auto &op : expr.operands())
    fold_nan_builtins(op, ns);

  if(
    expr.id() != ID_side_effect ||
    to_side_effect_expr(expr).get_statement() != ID_function_call ||
    expr.type().id() != ID_floatbv)
  {
    return;
  }
  const auto &call = to_side_effect_expr_function_call(expr);
  if(call.function().id() != ID_symbol || call.arguments().size() != 1)
    return;
  const irep_idt &identifier = to_symbol_expr(call.function()).identifier();
  static const std::set<irep_idt> nan_builtins{
    "__builtin_nan",
    "__builtin_nanf",
    "__builtin_nanl",
    "__builtin_nans",
    "__builtin_nansf",
    "__builtin_nansl"};
  if(nan_builtins.count(identifier) == 0)
    return;
  const exprt *string = string_start(call.arguments().front(), ns);
  if(
    string != nullptr && string->id() == ID_string_constant &&
    is_string_literal(*string) &&
    is_nan_payload(id2string(to_string_constant(*string).value())))
  {
    expr =
      ieee_float_valuet::NaN(ieee_float_spect{to_floatbv_type(expr.type())})
        .to_expr();
  }
}

// The answers outside constant expressions.
//
// Measured on gcc 10, 11, 12, 13, 14 and 16.2 and clang 14, 15, 16, 17, 18,
// 20 and 23, each at -O0, -O1, -O2, -O3 and -Os (65 configurations), the
// answers differ between compiler versions and optimisation levels.  Outside
// constant expressions an answer is therefore exact only where the
// documentation fixes it or where all these configurations agree: 1 for a
// constant expression whose evaluation is defined, 0 for an argument with an
// evaluated side effect other than a call of a named function or a
// statement expression (GCC answers 1 for some of these, as for
// `__builtin_abs(-3)` or `({ 3; })`), and either answer otherwise.  A side
// effect in an operand that a condition discards is evaluated only if no
// compiler knows the value of the condition: Clang and GCC with optimisation
// know the values of const-qualified objects (`cj ? 1 : j++`), GCC uses
// algebraic identities (`j * 0 ? j++ : 1`).

/// Whether the argument \p e of __builtin_constant_p reads a const-qualified
/// object that is not usable in constant expressions (cpp_constant_value).
/// The front ends use the values of such objects depending on the compiler,
/// its version and the optimisation level: in a function body, GCC uses them
/// only with optimisation, and clang 14 to 16 do not use the elements of
/// const-qualified arrays.
static bool reads_const_object(const exprt &e, const namespacet &ns)
{
  if(e.id() == ID_address_of)
    return false;
  if(e.id() == ID_symbol)
  {
    return e.type().id() != ID_code && is_const_qualified(e.type()) &&
           !cpp_constant_value(to_symbol_expr(e), ns).has_value();
  }
  return std::any_of(
    e.operands().begin(),
    e.operands().end(),
    [&ns](const exprt &op) { return reads_const_object(op, ns); });
}

exprt c_typecheck_baset::builtin_constant_p_answer(
  const exprt &argument,
  const typet &type,
  const source_locationt &source_location) const
{
  exprt e = argument;
  lower_gcc_conditional_expressions(e);
  fold_nan_builtins(e, *this);

  const constant_expressiont is_constant_expression{*this};
  const side_effectt side_effect = evaluated_side_effect(
    e,
    true,
    [&is_constant_expression](const exprt &condition)
    { return is_constant_expression.known_condition(condition); },
    true,
    *this);

  // documented: "Any expression that has side-effects makes the function
  // return 0"
  if(side_effect == side_effectt::OTHER)
    return from_integer(0, type).with_source_location(source_location);

  if(side_effect == side_effectt::NONE && is_constant_expression(e))
    return from_integer(1, type).with_source_location(source_location);

  // the front end's answer for constant expressions, and 0 or 1 at run time
  const bool clang = config.ansi_c.mode == configt::ansi_ct::flavourt::CLANG;
  exprt result =
    from_integer(builtin_constant_pt{*this, clang}(e) ? 1 : 0, type);
  result.add_source_location() = source_location;
  result.add(ID_C_run_time_value) = typecast_exprt{
    side_effect_expr_nondett{bool_typet{}, source_location}, type};
  // The front end's answer is CBMC's model of the front end, which does not
  // fold calls and statement expressions, which compilers fold where they can
  // (`__builtin_abs(-3)`, a call of a constexpr function in C++, `({ 3; })`),
  // and which models the use of const-qualified objects by one compiler
  // version and optimisation level only.  A constant expression that is kept
  // for run time then keeps the choice (strip_certain_run_time_values).
  if(side_effect == side_effectt::MAYBE || reads_const_object(e, *this))
    result.set(ID_C_uncertain_front_end_answer, true);
  return result;
}

/// Replace the answers of __builtin_constant_p in \p expr by the front end's
/// answers, and the expressions that carry ID_C_front_end_value by that
/// value.  With \p certain_only, keep the answers that carry
/// ID_C_uncertain_front_end_answer.
static void remove_run_time_values(exprt &expr, bool certain_only)
{
  if(const irept &value = expr.find(ID_C_front_end_value); value.is_not_nil())
  {
    exprt front_end_value = static_cast<const exprt &>(value);
    expr.swap(front_end_value);
    return;
  }
  if(!certain_only || !expr.get_bool(ID_C_uncertain_front_end_answer))
  {
    expr.remove(ID_C_run_time_value);
    expr.remove(ID_C_uncertain_front_end_answer);
  }
  for(auto &op : expr.operands())
    remove_run_time_values(op, certain_only);
}

void c_typecheck_baset::strip_run_time_values(exprt &expr)
{
  remove_run_time_values(expr, false);
}

void c_typecheck_baset::strip_certain_run_time_values(exprt &expr)
{
  remove_run_time_values(expr, true);
}

bool c_typecheck_baset::has_run_time_value(const exprt &expr)
{
  if(
    expr.find(ID_C_run_time_value).is_not_nil() ||
    expr.find(ID_C_front_end_value).is_not_nil())
  {
    return true;
  }
  return std::any_of(
    expr.operands().begin(),
    expr.operands().end(),
    [](const exprt &op) { return has_run_time_value(op); });
}

bool c_typecheck_baset::has_deferred_answer(const exprt &expr)
{
  if(
    (expr.find(ID_C_run_time_value).is_not_nil() && expr.is_constant() &&
     to_constant_expr(expr).is_zero()) ||
    expr.find(ID_C_front_end_value).is_not_nil())
  {
    return true;
  }
  return std::any_of(
    expr.operands().begin(),
    expr.operands().end(),
    [](const exprt &op) { return has_deferred_answer(op); });
}

bool c_typecheck_baset::is_constant_expression(const exprt &expr) const
{
  return constant_expressiont{*this}(expr);
}

bool c_typecheck_baset::is_potentially_constant_type(const typet &type)
{
  return is_const_qualified(type) &&
         (type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
          type.id() == ID_bool || type.id() == ID_c_bool ||
          type.id() == ID_c_enum_tag);
}
