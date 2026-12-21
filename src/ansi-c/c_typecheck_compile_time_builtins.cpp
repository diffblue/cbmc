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
/// `__builtin_constant_p(e)` is the answer of the front end of the compiler
/// that the configuration selects (builtin_constant_pt, modelled after gcc 13
/// and clang 18 without optimisation), which constant expressions need.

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
/// expressions: a const-qualified (not volatile) variable of integral or
/// enumeration type that a constant initializes (N5008 [expr.const]/3).
std::optional<exprt>
cpp_constant_value(const symbol_exprt &e, const namespacet &ns)
{
  const symbolt *symbol = nullptr;
  if(ns.lookup(e.identifier(), symbol) || symbol->mode != ID_cpp)
    return {};
  const typet &type = symbol->type;
  if(
    !is_const_qualified(type) ||
    (type.id() != ID_signedbv && type.id() != ID_unsignedbv &&
     type.id() != ID_bool && type.id() != ID_c_bool &&
     type.id() != ID_c_enum_tag))
  {
    return {};
  }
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

/// The value of a condition, if it is known.
using known_conditiont = std::function<std::optional<bool>(const exprt &)>;

/// Whether \p e has a side effect in an operand that is evaluated: the
/// operands that a known condition of `?:`, `&&` and `||` discards are not.
/// \p read says whether the value of \p e is read (it is not for the operand
/// of `&`).  The known condition is only asked for where it matters.
bool has_evaluated_side_effect(
  const exprt &e,
  bool read,
  const known_conditiont &known_condition)
{
  auto has_side_effect = [&](const exprt &op, bool read_op = true)
  { return has_evaluated_side_effect(op, read_op, known_condition); };

  if(e.id() == ID_side_effect)
    return true;

  if(read && is_volatile_read(e))
    return true;

  if(e.id() == ID_if)
  {
    const if_exprt &if_expr = to_if_expr(e);
    if(has_side_effect(if_expr.cond()))
      return true;
    const bool true_case = has_side_effect(if_expr.true_case());
    const bool false_case = has_side_effect(if_expr.false_case());
    if(true_case == false_case)
      return true_case;
    const auto condition = known_condition(if_expr.cond());
    return !condition.has_value() || (*condition ? true_case : false_case);
  }

  if(e.id() == ID_and || e.id() == ID_or)
  {
    const auto &operands = e.operands();
    for(std::size_t i = 0; i < operands.size(); ++i)
    {
      if(!has_side_effect(operands[i]))
        continue;
      // `0 && x' and `1 || x' do not evaluate x
      for(std::size_t k = 0; k < i; ++k)
      {
        const auto condition = known_condition(operands[k]);
        if(condition.has_value() && *condition == (e.id() == ID_or))
          return false;
      }
      return true;
    }
    return false;
  }

  const bool read_operands = e.id() != ID_address_of;
  return std::any_of(
    e.operands().begin(),
    e.operands().end(),
    [&](const exprt &op) { return has_side_effect(op, read_operands); });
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
    if(has_evaluated_side_effect(
         e,
         true,
         [this](const exprt &condition)
         { return constant_condition(condition); }))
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

bool c_typecheck_baset::builtin_constant_p(const exprt &argument) const
{
  exprt e = argument;
  lower_gcc_conditional_expressions(e);
  fold_nan_builtins(e, *this);
  return builtin_constant_pt{
    *this, config.ansi_c.mode == configt::ansi_ct::flavourt::CLANG}(e);
}
