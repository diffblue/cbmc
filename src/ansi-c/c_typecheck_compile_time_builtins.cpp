/*******************************************************************\

Module: ANSI-C Language Type Checking: compile-time queries

Author: Kiro

\*******************************************************************/

/// \file
/// ANSI-C Language Type Checking: the built-in functions that ask what the
/// compiler knows about an expression at compile time, __builtin_constant_p
/// (GCC manual, "Other Built-in Functions Provided by GCC") and
/// __builtin_object_size (GCC manual, "Object Size Checking").
///
/// The answers of GCC and Clang depend on the compiler version and on the
/// optimisation level where the optimisers learn more than the front end
/// does (the argument of an inlined function, the target of a pointer
/// variable).  builtin_constant_pt and builtin_object_sizet give the
/// answers of the front end of the compiler that the configuration selects
/// (modelled after gcc 13 and clang 18 without optimisation), which constant
/// expressions need.  Outside constant expressions the answers are exact
/// only where all compilers agree, and otherwise nondeterministic (see
/// builtin_constant_p_answer and builtin_object_size_answer).

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/expr_util.h>
#include <util/ieee_float.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table_base.h>

#include "c_typecheck_base.h"
#include "gcc_conditional_expression.h"

#include <algorithm>
#include <functional>
#include <set>

namespace
{
/// Decides `__builtin_constant_p(e)` for the compiler that the configuration
/// selects.  GCC answers 1 when its front end folds e to a constant, with
/// algebraic identities (`j * 0` is constant) but without the values of
/// const-qualified objects.  Clang answers 1 when its constant evaluator can
/// evaluate e: it uses the values of const-qualified objects with constant
/// initializers, but no algebraic identities (`j * 0` is not constant), and
/// it evaluates `1 / 0`.  Both answer 0 when e has a side effect in an
/// operand that is evaluated, and for a pointer that is neither a constant
/// address (a null pointer plus a constant) nor the address of the first
/// character of a string literal.
class builtin_constant_pt
{
public:
  builtin_constant_pt(const namespacet &ns, bool clang) : ns(ns), clang(clang)
  {
  }

  bool operator()(const exprt &e) const
  {
    if(has_evaluated_side_effect(e, true))
      return false;

    if(
      e.type().id() == ID_struct || e.type().id() == ID_struct_tag ||
      e.type().id() == ID_union || e.type().id() == ID_union_tag)
    {
      return false;
    }

    if(clang && !evaluates(e))
      return false;

    if(!clang && has_evaluated_object(e))
      return false;

    if(is_string_literal(e))
      return true;

    exprt simplified = e;
    if(!clang)
      substitute_cpp_constants(simplified);
    simplify(simplified, ns);

    if(e.type().id() == ID_pointer)
      return is_constant_pointer(simplified);

    return clang || simplified.is_constant() || simplified.id() == ID_infinity;
  }

private:
  const namespacet &ns;
  const bool clang;
  /// The const-qualified objects whose values are being evaluated, against
  /// an initializer that names its own object (`const int x = x;`).
  mutable std::set<irep_idt> evaluating;

  /// A string literal: an array of characters, or of wide characters.
  static bool is_string_literal(const exprt &e)
  {
    return e.id() == ID_string_constant ||
           (e.id() == ID_array && e.get_bool(ID_C_string_constant));
  }

  /// The address of the first character of a string literal, possibly
  /// converted to another pointer type.
  bool is_string_start(const exprt &e) const
  {
    const exprt &pointer = skip_typecast(e);
    if(pointer.id() != ID_address_of)
      return false;
    const exprt &object = to_address_of_expr(pointer).object();
    if(is_string_literal(object))
      return true;
    return object.id() == ID_index &&
           is_string_literal(to_index_expr(object).array()) &&
           simplify_expr(to_index_expr(object).index(), ns) == 0;
  }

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
    return is_constant_address(e) || is_string_start(e);
  }

  /// The value of the condition \p condition if the compiler knows it.
  std::optional<bool> constant_condition(const exprt &condition) const
  {
    if(clang && !evaluates(condition))
      return {};
    const exprt simplified = simplify_expr(condition, ns);
    if(!simplified.is_constant())
      return {};
    return simplified != 0 && simplified != false;
  }

  /// Whether \p e has a side effect, or reads a volatile object, in an
  /// operand that is evaluated: the operands that a known condition of `?:`,
  /// `&&` and `||` discards are not.  \p read says whether the value of \p e
  /// is read (it is not for the operand of `&`).
  bool has_evaluated_side_effect(const exprt &e, bool read) const
  {
    if(e.id() == ID_side_effect)
      return true;

    if(
      read && (e.id() == ID_symbol || e.id() == ID_dereference) &&
      e.type().get_bool(ID_C_volatile))
    {
      return true;
    }

    if(e.id() == ID_if)
    {
      const if_exprt &if_expr = to_if_expr(e);
      if(has_evaluated_side_effect(if_expr.cond(), true))
        return true;
      const auto condition = constant_condition(if_expr.cond());
      if(condition.has_value())
      {
        return has_evaluated_side_effect(
          *condition ? if_expr.true_case() : if_expr.false_case(), true);
      }
    }
    else if(e.id() == ID_and || e.id() == ID_or)
    {
      for(const auto &op : e.operands())
      {
        if(has_evaluated_side_effect(op, true))
          return true;
        // `0 && x' and `1 || x' do not evaluate x
        const auto value = constant_condition(op);
        if(value.has_value() && *value == (e.id() == ID_or))
          return false;
      }
      return false;
    }

    const bool read_operands = e.id() != ID_address_of;
    return std::any_of(
      e.operands().begin(),
      e.operands().end(),
      [this, read_operands](const exprt &op)
      { return has_evaluated_side_effect(op, read_operands); });
  }

  /// Without optimisation GCC folds neither compound literals, which are
  /// objects, nor reads of the characters of a string literal.
  bool has_evaluated_object(const exprt &e) const
  {
    if(e.id() == ID_compound_literal)
      return true;
    // `&"abc"[0]' reads nothing
    if(e.id() == ID_address_of)
      return false;
    if(
      (e.id() == ID_index && is_string_literal(to_index_expr(e).array())) ||
      (e.id() == ID_dereference &&
       is_string_start(to_dereference_expr(e).pointer())))
    {
      return true;
    }
    if(e.id() == ID_if)
    {
      const if_exprt &if_expr = to_if_expr(e);
      const auto condition = constant_condition(if_expr.cond());
      if(condition.has_value())
      {
        return has_evaluated_object(if_expr.cond()) ||
               has_evaluated_object(
                 *condition ? if_expr.true_case() : if_expr.false_case());
      }
    }
    return std::any_of(
      e.operands().begin(),
      e.operands().end(),
      [this](const exprt &op) { return has_evaluated_object(op); });
  }

  /// In C++, a const-qualified variable of integral or enumeration type that
  /// a constant initializes is usable in constant expressions (N5008
  /// [expr.const]/3), and GCC folds it: replace such variables in \p e by
  /// their values.
  void substitute_cpp_constants(exprt &e) const
  {
    if(e.id() == ID_address_of)
      return;
    if(e.id() == ID_symbol)
    {
      const symbolt *symbol = nullptr;
      if(
        !ns.lookup(to_symbol_expr(e).identifier(), symbol) &&
        symbol->mode == ID_cpp && is_const_qualified(symbol->type) &&
        (symbol->type.id() == ID_signedbv ||
         symbol->type.id() == ID_unsignedbv || symbol->type.id() == ID_bool ||
         symbol->type.id() == ID_c_bool || symbol->type.id() == ID_c_enum_tag))
      {
        exprt value = simplify_expr(symbol->value, ns);
        if(value.is_constant())
          e = typecast_exprt::conditional_cast(value, e.type());
      }
      return;
    }
    for(auto &op : e.operands())
      substitute_cpp_constants(op);
  }

  /// Whether \p type is const-qualified and not volatile; an array type is
  /// when its element type is.
  static bool is_const_qualified(const typet &type)
  {
    if(type.id() == ID_array)
      return is_const_qualified(to_array_type(type).element_type());
    return type.get_bool(ID_C_constant) && !type.get_bool(ID_C_volatile);
  }

  /// Whether Clang's constant evaluator can evaluate \p e.
  bool evaluates(const exprt &e) const
  {
    if(e.is_constant() || e.id() == ID_infinity || is_string_literal(e))
      return true;

    if(e.id() == ID_symbol)
    {
      // the value of a const-qualified object with a constant initializer
      const symbolt *symbol = nullptr;
      const irep_idt &identifier = to_symbol_expr(e).identifier();
      if(
        ns.lookup(identifier, symbol) || symbol->type.id() == ID_code ||
        !is_const_qualified(symbol->type) || symbol->value.is_nil() ||
        symbol->value.id() == ID_nondet ||
        !evaluating.insert(identifier).second)
      {
        return false;
      }
      const bool result = evaluates(symbol->value);
      evaluating.erase(identifier);
      return result;
    }

    if(e.id() == ID_address_of)
      return is_string_start(e);

    if(e.id() == ID_dereference)
      return is_string_start(to_dereference_expr(e).pointer());

    if(e.id() == ID_if)
    {
      const if_exprt &if_expr = to_if_expr(e);
      const auto condition = constant_condition(if_expr.cond());
      return condition.has_value() &&
             evaluates(*condition ? if_expr.true_case() : if_expr.false_case());
    }

    if(e.id() == ID_and || e.id() == ID_or)
    {
      for(const auto &op : e.operands())
      {
        const auto value = constant_condition(op);
        if(!value.has_value())
          return false;
        if(*value == (e.id() == ID_or))
          return true;
      }
      return true;
    }

    // the left operand has no side effect: its value is not used
    if(e.id() == ID_comma)
      return evaluates(to_binary_expr(e).op1());

    // the elements of an array compound literal are not constants, those of
    // a string literal and of a const-qualified array are
    if(e.id() == ID_index)
    {
      const index_exprt &index_expr = to_index_expr(e);
      return index_expr.array().id() != ID_compound_literal &&
             evaluates(index_expr.array()) && evaluates(index_expr.index());
    }

    // a comparison or difference of addresses
    if(
      e.operands().size() == 2 &&
      to_binary_expr(e).op0().type().id() == ID_pointer &&
      to_binary_expr(e).op1().type().id() == ID_pointer &&
      e.type().id() != ID_pointer)
    {
      return simplify_expr(e, ns).is_constant();
    }

    if(e.id() == ID_side_effect || e.id() == ID_nondet_symbol)
      return false;

    return !e.operands().empty() &&
           std::all_of(
             e.operands().begin(),
             e.operands().end(),
             [this](const exprt &op) { return evaluates(op); });
  }
};
} // namespace

/// Replace the calls of `__builtin_nan("...")` and its variants in \p expr by
/// a NaN: both compilers fold them to constants.
static void fold_nan_builtins(exprt &expr)
{
  for(auto &op : expr.operands())
    fold_nan_builtins(op);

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
  const exprt &argument = skip_typecast(call.arguments().front());
  if(
    nan_builtins.count(identifier) != 0 && argument.id() == ID_address_of &&
    skip_typecast(to_address_of_expr(argument).object()).id() == ID_index &&
    to_index_expr(skip_typecast(to_address_of_expr(argument).object()))
        .array()
        .id() == ID_string_constant)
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
  fold_nan_builtins(e);
  return builtin_constant_pt{
    *this, config.ansi_c.mode == configt::ansi_ct::flavourt::CLANG}(e);
}

namespace
{
/// What the front end knows about the target of a pointer: the object, the
/// offset of the pointer into it, and the closest surrounding subobject (GCC
/// manual, "Object Size Checking").  The subobject is the member or the array
/// that the designator of the target names: `s.b` for `&s.b[2]`, `buf` for
/// `&buf[3]`, `s.a` for `&s.a`.
struct pointer_targett
{
  /// the object: a symbol, a string literal, an array constant or a compound
  /// literal
  exprt root;
  mp_integer object_size;
  mp_integer offset;
  /// whether the subobject is known
  bool designated = true;
  /// offset of the subobject in the object, its size, and the type of its
  /// elements (its own type if it is no array)
  mp_integer subobject_offset;
  std::optional<mp_integer> subobject_size;
  typet element_type;
};

/// Decides `__builtin_object_size(pointer, type)` for the compiler that the
/// configuration selects, where its front end knows the target of the
/// pointer: the address of an object or of a member or element of one with
/// constant indices, and pointer arithmetic with constants on such an
/// address.  Both compilers do not know the targets of pointer variables or
/// of conditional expressions with a condition that is not constant, and
/// give no answer for an argument with side effects.  Without optimisation
/// GCC
///  - knows no subobject (types 1 and 3) after pointer arithmetic;
///  - knows nothing after pointer arithmetic with a negative offset, and
///    after the dereference of a pointer converted to another type;
///  - knows nothing about compound literals.
/// Clang keeps the subobject while pointer arithmetic counts the elements of
/// an array and stays within it, and otherwise answers the size of the
/// remaining object (type 1) or 0 (type 3).  For a conditional expression it
/// answers the maximum (types 0 and 1) or the minimum (type 2) of the
/// answers for its operands, and 0 for type 3.
class builtin_object_sizet
{
public:
  builtin_object_sizet(const namespacet &ns, bool clang) : ns(ns), clang(clang)
  {
  }

  /// The value of `__builtin_object_size(pointer, type)`, if the front end
  /// knows the target of \p pointer.
  std::optional<mp_integer>
  operator()(const exprt &pointer, const mp_integer &type) const
  {
    if(has_subexpr(pointer, ID_side_effect))
      return {};
    return object_size(pointer, type);
  }

  /// The target of \p pointer, if the front end knows its object.
  std::optional<pointer_targett> target(const exprt &pointer) const
  {
    if(has_subexpr(pointer, ID_side_effect))
      return {};
    return pointer_target(pointer);
  }

private:
  const namespacet &ns;
  const bool clang;

  std::optional<mp_integer>
  object_size(const exprt &pointer, const mp_integer &type) const
  {
    // a conversion between pointer types does not change the target
    if(
      pointer.id() == ID_typecast &&
      to_typecast_expr(pointer).op().type().id() == ID_pointer)
    {
      return object_size(to_typecast_expr(pointer).op(), type);
    }

    if(const auto if_expr = expr_try_dynamic_cast<if_exprt>(pointer))
      return conditional_object_size(*if_expr, type);

    const auto target = pointer_target(pointer);
    if(!target.has_value())
      return {};

    if(!clang && !target->designated && (type == 1 || type == 3))
      return {};

    if(target->offset < 0 || target->offset > target->object_size)
      return mp_integer{0};
    const mp_integer remaining = target->object_size - target->offset;

    // types 0 and 2 count the bytes to the end of the object
    if(type == 0 || type == 2)
      return remaining;

    // types 1 and 3 count the bytes to the end of the subobject; when the
    // subobject is unknown, type 1 is an upper bound and type 3 a lower one
    if(!target->designated || !target->subobject_size.has_value())
      return type == 1 ? remaining : mp_integer{0};
    const mp_integer subobject_remaining =
      target->subobject_offset + *target->subobject_size - target->offset;
    return std::max(mp_integer{0}, std::min(remaining, subobject_remaining));
  }

  std::optional<mp_integer>
  conditional_object_size(const if_exprt &if_expr, const mp_integer &type) const
  {
    const exprt condition = simplify_expr(if_expr.cond(), ns);
    if(condition.is_constant())
    {
      return object_size(
        condition != 0 && condition != false ? if_expr.true_case()
                                             : if_expr.false_case(),
        type);
    }
    if(!clang)
      return {};
    const auto true_case = object_size(if_expr.true_case(), type);
    const auto false_case = object_size(if_expr.false_case(), type);
    if(!true_case.has_value() || !false_case.has_value())
      return {};
    if(type == 3)
      return mp_integer{0};
    return type == 2 ? std::min(*true_case, *false_case)
                     : std::max(*true_case, *false_case);
  }

  static typet unqualified(typet type)
  {
    type.remove(ID_C_constant);
    type.remove(ID_C_volatile);
    type.remove(ID_C_restricted);
    return type;
  }

  std::optional<mp_integer> size(const typet &type) const
  {
    const auto bytes = pointer_offset_size(type, ns);
    if(!bytes.has_value())
      return {};
    return bytes->get();
  }

  std::optional<mp_integer> constant_integer(const exprt &e) const
  {
    return numeric_cast<mp_integer>(simplify_expr(e, ns));
  }

  /// The target of the pointer \p pointer.
  std::optional<pointer_targett> pointer_target(const exprt &pointer) const
  {
    if(pointer.type().id() != ID_pointer)
      return {};

    if(pointer.id() == ID_typecast)
    {
      // a conversion between pointer types does not change the target
      const exprt &op = to_typecast_expr(pointer).op();
      if(op.type().id() != ID_pointer)
        return {};
      return pointer_target(op);
    }

    if(pointer.id() == ID_address_of)
      return lvalue_target(to_address_of_expr(pointer).object());

    if(pointer.id() == ID_comma)
      return pointer_target(to_binary_expr(pointer).op1());

    if(pointer.id() == ID_plus || pointer.id() == ID_minus)
      return pointer_arithmetic_target(to_binary_expr(pointer));

    return {};
  }

  /// The target of `p + n` or `p - n`.
  std::optional<pointer_targett>
  pointer_arithmetic_target(const binary_exprt &binary) const
  {
    const bool pointer_first = binary.op0().type().id() == ID_pointer;
    const exprt &base = pointer_first ? binary.op0() : binary.op1();
    const auto count =
      constant_integer(pointer_first ? binary.op1() : binary.op0());
    if(!count.has_value() || (binary.id() == ID_minus && !pointer_first))
      return {};

    auto target = pointer_target(base);
    if(!target.has_value())
      return {};

    // pointer arithmetic on void * is a GCC extension that counts bytes
    const typet &pointee = to_pointer_type(base.type()).base_type();
    const auto element_size =
      pointee.id() == ID_empty ? std::optional<mp_integer>{1} : size(pointee);
    if(!element_size.has_value() || *element_size == 0)
      return {};

    const mp_integer delta =
      (binary.id() == ID_minus ? -*count : *count) * *element_size;
    if(delta == 0)
      return target;
    if(!clang && delta < 0)
      return {};
    target->offset += delta;

    // Clang keeps the subobject while the arithmetic counts its elements and
    // stays within it, up to one past its end
    if(
      clang && target->designated &&
      unqualified(pointee) == unqualified(target->element_type) &&
      target->subobject_size.has_value())
    {
      const mp_integer index = target->offset - target->subobject_offset;
      target->designated = index >= 0 && index <= *target->subobject_size &&
                           index % *element_size == 0;
    }
    else
      target->designated = false;
    return target;
  }

  /// The target of `&lvalue`.
  std::optional<pointer_targett> lvalue_target(const exprt &lvalue) const
  {
    if(
      lvalue.id() == ID_symbol || lvalue.id() == ID_string_constant ||
      lvalue.id() == ID_array || (clang && lvalue.id() == ID_compound_literal))
    {
      if(lvalue.type().id() == ID_code)
        return {};
      const auto object_size = size(lvalue.type());
      if(!object_size.has_value())
        return {};
      pointer_targett target;
      target.root = lvalue;
      target.object_size = *object_size;
      target.offset = 0;
      target.subobject_offset = 0;
      target.subobject_size = *object_size;
      target.element_type = lvalue.type();
      return target;
    }

    if(lvalue.id() == ID_dereference)
    {
      // `*p' designates the element that p points to; the subobject is
      // unknown if p points to another type
      const exprt &pointer = to_dereference_expr(lvalue).pointer();
      auto target = pointer_target(pointer);
      if(!target.has_value())
        return {};
      if(
        unqualified(to_pointer_type(pointer.type()).base_type()) !=
        unqualified(target->element_type))
      {
        if(!clang)
          return {};
        target->designated = false;
      }
      return target;
    }

    // the left operand has no side effect
    if(lvalue.id() == ID_comma)
      return lvalue_target(to_binary_expr(lvalue).op1());

    if(lvalue.id() == ID_member)
      return member_target(to_member_expr(lvalue));

    if(lvalue.id() == ID_index)
      return index_target(to_index_expr(lvalue));

    return {};
  }

  /// The target of `&compound.member`: the member is the subobject.
  std::optional<pointer_targett> member_target(const member_exprt &member) const
  {
    auto target = lvalue_target(member.compound());
    if(!target.has_value())
      return {};
    const typet &compound_type = member.compound().type();
    if(compound_type.id() == ID_struct || compound_type.id() == ID_struct_tag)
    {
      const struct_typet &struct_type =
        compound_type.id() == ID_struct_tag
          ? ns.follow_tag(to_struct_tag_type(compound_type))
          : to_struct_type(compound_type);
      const auto offset =
        member_offset(struct_type, member.get_component_name(), ns);
      if(!offset.has_value())
        return {};
      target->offset += offset->get();
    }
    else if(
      compound_type.id() != ID_union && compound_type.id() != ID_union_tag)
    {
      return {};
    }
    target->subobject_offset = target->offset;
    target->subobject_size = size(member.type());
    target->element_type = member.type();
    return target;
  }

  /// The target of `&array[index]`: the array is the subobject.
  std::optional<pointer_targett>
  index_target(const index_exprt &index_expr) const
  {
    const auto index = constant_integer(index_expr.index());
    if(!index.has_value() || index_expr.array().type().id() != ID_array)
      return {};
    auto target = lvalue_target(index_expr.array());
    if(!target.has_value())
      return {};
    const typet &element_type =
      to_array_type(index_expr.array().type()).element_type();
    const auto element_size = size(element_type);
    if(!element_size.has_value())
      return {};
    target->subobject_offset = target->offset;
    target->subobject_size = size(index_expr.array().type());
    target->element_type = element_type;
    target->offset += *index * *element_size;
    return target;
  }
};
} // namespace

std::optional<mp_integer> c_typecheck_baset::builtin_object_size(
  const exprt &pointer,
  const mp_integer &type) const
{
  return builtin_object_sizet{
    *this,
    config.ansi_c.mode == configt::ansi_ct::flavourt::CLANG}(pointer, type);
}

// The answers outside constant expressions.
//
// Measured on gcc 10, 11, 12, 13, 14 and 16.2 and clang 14, 15, 16, 17, 18,
// 20 and 23, each at -O0, -O1, -O2, -O3 and -Os (65 configurations;
// __builtin_dynamic_object_size: gcc 12 and later, 55 configurations), the
// answers differ between compiler versions and optimisation levels, and
// some (gcc 14 and later for type 1 of a conditional expression) are not
// even within the bounds that the GCC manual documents.  Outside constant
// expressions an answer is therefore exact only where the documentation
// fixes it or where all these configurations agree, and nondeterministic
// otherwise: any value that the compilers may give.  Constant expressions
// need a single value; there the front-end answer above is used (see
// resolve_compile_time_answers).

namespace
{
/// Whether an expression is a constant expression of C (C11 6.6) or C++
/// (N5008 [expr.const]) whose evaluation is defined: no division by zero,
/// overflow or shift beyond the width, and no non-finite floating-point
/// result of finite operands.  Every compiler must evaluate these at compile
/// time, so __builtin_constant_p answers 1.  String literals (more precisely
/// the address of their first character) and the results of
/// __builtin_constant_p and __builtin_object_size, which are compile-time
/// constants, count as well.
class constant_expressiont
{
public:
  explicit constant_expressiont(const namespacet &ns) : ns(ns)
  {
  }

  bool operator()(const exprt &e) const
  {
    if(e.is_constant() || is_string_literal(e) || is_string_start(e))
      return true;

    if(e.id() == ID_symbol)
      return is_cpp_constant_variable(to_symbol_expr(e));

    if(e.id() == ID_typecast)
    {
      const exprt &op = to_typecast_expr(e).op();
      if(e.type().id() == ID_pointer)
        return op.is_constant() && simplify_expr(op, ns) == 0;
      return is_arithmetic(e.type()) && is_arithmetic(op.type()) && (*this)(op);
    }

    if(
      e.id() == ID_unary_minus || e.id() == ID_unary_plus || e.id() == ID_not ||
      e.id() == ID_bitnot || e.id() == ID_plus || e.id() == ID_minus ||
      e.id() == ID_mult || e.id() == ID_div || e.id() == ID_mod ||
      e.id() == ID_shl || e.id() == ID_ashr || e.id() == ID_lshr ||
      e.id() == ID_bitand || e.id() == ID_bitor || e.id() == ID_bitxor ||
      e.id() == ID_equal || e.id() == ID_notequal || e.id() == ID_lt ||
      e.id() == ID_le || e.id() == ID_gt || e.id() == ID_ge ||
      e.id() == ID_and || e.id() == ID_or || e.id() == ID_if)
    {
      for(const auto &op : e.operands())
      {
        if(
          !(*this)(op) ||
          (!is_arithmetic(op.type()) && op.type() != bool_typet{}))
          return false;
      }
      return !e.operands().empty() && is_defined(e);
    }

    return false;
  }

private:
  const namespacet &ns;

  static bool is_arithmetic(const typet &type)
  {
    return type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
           type.id() == ID_floatbv || type.id() == ID_c_bool ||
           type.id() == ID_bool || type.id() == ID_c_enum_tag ||
           type.id() == ID_c_enum || type.id() == ID_c_bit_field;
  }

  static bool is_string_literal(const exprt &e)
  {
    return e.id() == ID_string_constant ||
           (e.id() == ID_array && e.get_bool(ID_C_string_constant));
  }

  bool is_string_start(const exprt &e) const
  {
    const exprt &pointer = skip_typecast(e);
    if(pointer.id() != ID_address_of)
      return false;
    const exprt &object = to_address_of_expr(pointer).object();
    return is_string_literal(object) ||
           (object.id() == ID_index &&
            is_string_literal(to_index_expr(object).array()) &&
            simplify_expr(to_index_expr(object).index(), ns) == 0);
  }

  /// In C++ a const-qualified integral or enumeration variable that a
  /// constant initializes is usable in constant expressions (N5008
  /// [expr.const]/3).
  bool is_cpp_constant_variable(const symbol_exprt &e) const
  {
    const symbolt *symbol = nullptr;
    if(ns.lookup(e.identifier(), symbol) || symbol->mode != ID_cpp)
      return false;
    const typet &type = symbol->type;
    return type.get_bool(ID_C_constant) && !type.get_bool(ID_C_volatile) &&
           (type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
            type.id() == ID_bool || type.id() == ID_c_bool ||
            type.id() == ID_c_enum_tag) &&
           simplify_expr(symbol->value, ns).is_constant();
  }

  /// Whether the evaluation of \p e, whose operands are constant
  /// expressions, is defined.
  bool is_defined(const exprt &e) const
  {
    const exprt value = simplify_expr(e, ns);
    if(!value.is_constant())
      return false;

    if(e.type().id() == ID_floatbv)
    {
      // a non-finite result of finite operands (1.0 / 0.0)
      const ieee_float_valuet result{to_constant_expr(value)};
      if(!result.is_NaN() && !result.is_infinity())
        return true;
      return std::none_of(
        e.operands().begin(),
        e.operands().end(),
        [this](const exprt &op)
        {
          const exprt v = simplify_expr(op, ns);
          if(!v.is_constant() || v.type().id() != ID_floatbv)
            return true;
          const ieee_float_valuet f{to_constant_expr(v)};
          return !f.is_NaN() && !f.is_infinity();
        });
    }

    if(e.type().id() != ID_signedbv && e.type().id() != ID_unsignedbv)
      return true;

    std::vector<mp_integer> operands;
    for(const auto &op : e.operands())
    {
      const auto v = numeric_cast<mp_integer>(simplify_expr(op, ns));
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
    if(e.id() == ID_plus)
      exact = operands.at(0) + operands.at(1);
    else if(e.id() == ID_minus && operands.size() == 2)
      exact = operands.at(0) - operands.at(1);
    else if(e.id() == ID_mult)
      exact = operands.at(0) * operands.at(1);
    else if(e.id() == ID_unary_minus)
      exact = -operands.at(0);
    else if(e.id() == ID_div)
      exact = operands.at(0) / operands.at(1);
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

/// Whether \p e has a side effect, or reads a volatile object, in an operand
/// that is evaluated: the operands that a constant-expression condition of
/// `?:`, `&&` and `||` discards are not.  The GCC manual documents that
/// "any expression that has side-effects makes the function return 0", and
/// __builtin_object_size returns "don't know" for an argument with side
/// effects.  The answers of other nested compile-time queries are no side
/// effects.
bool has_evaluated_side_effect(const exprt &e, bool read, const namespacet &ns)
{
  if(e.find(ID_C_constant_expression_value).is_not_nil())
    return false;

  if(e.id() == ID_side_effect)
    return true;

  if(
    read && (e.id() == ID_symbol || e.id() == ID_dereference) &&
    e.type().get_bool(ID_C_volatile))
  {
    return true;
  }

  const constant_expressiont is_constant_expression{ns};
  auto known_value = [&](const exprt &condition) -> std::optional<bool>
  {
    if(!is_constant_expression(condition))
      return {};
    const exprt value = simplify_expr(condition, ns);
    if(!value.is_constant())
      return {};
    return value != 0 && value != false;
  };

  if(e.id() == ID_if)
  {
    const if_exprt &if_expr = to_if_expr(e);
    if(has_evaluated_side_effect(if_expr.cond(), true, ns))
      return true;
    if(const auto condition = known_value(if_expr.cond()))
    {
      return has_evaluated_side_effect(
        *condition ? if_expr.true_case() : if_expr.false_case(), true, ns);
    }
  }
  else if(e.id() == ID_and || e.id() == ID_or)
  {
    for(const auto &op : e.operands())
    {
      if(has_evaluated_side_effect(op, true, ns))
        return true;
      const auto value = known_value(op);
      if(value.has_value() && *value == (e.id() == ID_or))
        return false;
    }
    return false;
  }

  const bool read_operands = e.id() != ID_address_of;
  return std::any_of(
    e.operands().begin(),
    e.operands().end(),
    [&](const exprt &op)
    { return has_evaluated_side_effect(op, read_operands, ns); });
}

/// Whether \p e contains the answer of a __builtin_dynamic_object_size,
/// which need not be a compile-time constant.
bool has_dynamic_object_size(const exprt &e)
{
  if(
    e.find(ID_C_constant_expression_value).is_not_nil() &&
    e.get_bool(ID_C_dynamic))
  {
    return true;
  }
  return std::any_of(
    e.operands().begin(), e.operands().end(), has_dynamic_object_size);
}

/// The pointer \p pointer as a base pointer plus a constant number of bytes,
/// where the base pointer can be evaluated without dereferencing a pointer,
/// pointer arithmetic or side effects: the address of a variable, or the
/// value of a pointer variable.
std::optional<std::pair<exprt, mp_integer>>
base_and_offset(const exprt &pointer, const namespacet &ns)
{
  if(pointer.type().id() != ID_pointer)
    return {};

  auto size = [&ns](const typet &type) -> std::optional<mp_integer>
  {
    if(type.id() == ID_empty)
      return mp_integer{1};
    const auto bytes = pointer_offset_size(type, ns);
    if(!bytes.has_value())
      return {};
    return bytes->get();
  };

  std::function<std::optional<std::pair<exprt, mp_integer>>(const exprt &)>
    lvalue = [&](const exprt &e) -> std::optional<std::pair<exprt, mp_integer>>
  {
    if(
      e.id() == ID_symbol || e.id() == ID_string_constant || e.id() == ID_array)
    {
      if(e.type().id() == ID_code)
        return {};
      return std::pair<exprt, mp_integer>{address_of_exprt{e}, 0};
    }
    if(e.id() == ID_dereference)
      return base_and_offset(to_dereference_expr(e).pointer(), ns);
    if(e.id() == ID_comma)
      return lvalue(to_binary_expr(e).op1());
    if(e.id() == ID_member)
    {
      const member_exprt &member = to_member_expr(e);
      auto result = lvalue(member.compound());
      if(!result.has_value())
        return {};
      const typet &type = member.compound().type();
      if(type.id() == ID_struct || type.id() == ID_struct_tag)
      {
        const struct_typet &struct_type =
          type.id() == ID_struct_tag ? ns.follow_tag(to_struct_tag_type(type))
                                     : to_struct_type(type);
        const auto offset =
          member_offset(struct_type, member.get_component_name(), ns);
        if(!offset.has_value())
          return {};
        result->second += offset->get();
      }
      else if(type.id() != ID_union && type.id() != ID_union_tag)
        return {};
      return result;
    }
    if(e.id() == ID_index)
    {
      const index_exprt &index_expr = to_index_expr(e);
      const auto index =
        numeric_cast<mp_integer>(simplify_expr(index_expr.index(), ns));
      const auto element_size = size(e.type());
      if(!index.has_value() || !element_size.has_value())
        return {};
      auto result = lvalue(index_expr.array());
      if(!result.has_value())
        return {};
      result->second += *index * *element_size;
      return result;
    }
    return {};
  };

  if(pointer.id() == ID_typecast)
  {
    const exprt &op = to_typecast_expr(pointer).op();
    if(op.type().id() != ID_pointer)
      return {};
    return base_and_offset(op, ns);
  }
  if(pointer.id() == ID_symbol)
    return std::pair<exprt, mp_integer>{pointer, 0};
  if(pointer.id() == ID_address_of)
    return lvalue(to_address_of_expr(pointer).object());
  if(pointer.id() == ID_comma)
    return base_and_offset(to_binary_expr(pointer).op1(), ns);
  if(pointer.id() == ID_plus || pointer.id() == ID_minus)
  {
    const binary_exprt &binary = to_binary_expr(pointer);
    const bool pointer_first = binary.op0().type().id() == ID_pointer;
    if(pointer.id() == ID_minus && !pointer_first)
      return {};
    const exprt &base = pointer_first ? binary.op0() : binary.op1();
    const auto count = numeric_cast<mp_integer>(
      simplify_expr(pointer_first ? binary.op1() : binary.op0(), ns));
    const auto element_size = size(to_pointer_type(base.type()).base_type());
    if(!count.has_value() || !element_size.has_value())
      return {};
    auto result = base_and_offset(base, ns);
    if(!result.has_value())
      return {};
    result->second +=
      (pointer.id() == ID_minus ? -*count : *count) * *element_size;
    return result;
  }
  return {};
}

/// \p value as a constant of the unsigned type \p type, modulo its range.
exprt unsigned_constant(const mp_integer &value, const typet &type)
{
  const mp_integer modulus = power(2, to_bitvector_type(type).get_width());
  mp_integer result = value % modulus;
  if(result < 0)
    result += modulus;
  return from_integer(result, type);
}

/// Whether \p pointer has the form `&a[k][0]` where `a` is an array of
/// arrays that is no member: this is also what the decayed row `a[k]`
/// becomes, for which GCC takes the whole array `a` as the subobject (types
/// 1 and 3) while Clang takes the row.
bool is_row_of_array(const exprt &pointer)
{
  const exprt &address = skip_typecast(pointer);
  if(address.id() != ID_address_of)
    return false;
  const exprt &object = to_address_of_expr(address).object();
  if(object.id() != ID_index || to_index_expr(object).index() != 0)
    return false;
  const exprt &row = to_index_expr(object).array();
  return row.id() == ID_index && to_index_expr(row).array().id() != ID_member;
}
} // namespace

void c_typecheck_baset::resolve_compile_time_answers(exprt &expr)
{
  const irept &value = expr.find(ID_C_constant_expression_value);
  if(value.is_not_nil())
  {
    expr = typecast_exprt::conditional_cast(
      static_cast<const exprt &>(value), expr.type());
    return;
  }
  for(auto &op : expr.operands())
    resolve_compile_time_answers(op);
}

exprt c_typecheck_baset::builtin_constant_p_answer(
  const exprt &argument,
  const typet &type,
  const source_locationt &source_location) const
{
  exprt e = argument;
  lower_gcc_conditional_expressions(e);
  fold_nan_builtins(e);

  // documented: "Any expression that has side-effects makes the function
  // return 0"
  if(has_evaluated_side_effect(e, true, *this))
    return from_integer(0, type).with_source_location(source_location);

  // the answers of nested __builtin_constant_p and __builtin_object_size
  // are compile-time constants, those of __builtin_dynamic_object_size need
  // not be
  const bool dynamic = has_dynamic_object_size(e);
  resolve_compile_time_answers(e);
  if(!dynamic && constant_expressiont{*this}(e))
    return from_integer(1, type).with_source_location(source_location);

  // 0 or 1; in constant expressions the front-end answer
  exprt result = typecast_exprt{
    side_effect_expr_nondett{bool_typet{}, source_location}, type};
  result.add_source_location() = source_location;
  result.add(ID_C_constant_expression_value) =
    from_integer(builtin_constant_p(e) ? 1 : 0, type);
  return result;
}

exprt c_typecheck_baset::builtin_object_size_answer(
  const exprt &pointer,
  const mp_integer &type,
  bool dynamic,
  const source_locationt &source_location)
{
  const mp_integer unknown =
    type == 0 || type == 1 ? mp_integer{-1} : mp_integer{0};
  auto constant = [&](const mp_integer &value)
  {
    exprt result = from_integer(value, size_type());
    result.add_source_location() = source_location;
    if(dynamic)
      result.set(ID_C_dynamic, true);
    return result;
  };

  // documented: an argument with side effects is not evaluated, and the
  // answer is "don't know"
  if(has_evaluated_side_effect(pointer, true, *this))
    return constant(unknown);

  // where the target is known to GCC's front end, all 65 configurations
  // (55 for __builtin_dynamic_object_size) give the same answer, apart from
  // the subobject of a row of an array of arrays
  const auto exact = builtin_object_sizet{*this, false}(pointer, type);
  if(
    exact.has_value() &&
    !((type == 1 || type == 3) && is_row_of_array(pointer)))
    return constant(*exact);

  const bool clang = config.ansi_c.mode == configt::ansi_ct::flavourt::CLANG;
  const exprt front_end_answer = from_integer(
    builtin_object_sizet{*this, clang}(pointer, type).value_or(unknown),
    size_type());

  exprt result;
  const auto target = builtin_object_sizet{*this, true}.target(pointer);
  const auto base =
    target.has_value()
      ? std::optional<std::pair<
          exprt,
          mp_integer>>{{address_of_exprt{target->root}, target->offset}}
      : base_and_offset(pointer, *this);
  const irep_idt model = CPROVER_PREFIX "builtin_object_size";
  if(
    base.has_value() &&
    (symbol_table.has_symbol(model) || !builtin_factory(model)))
  {
    // the end of the subobject where it is certain, else (size_t)-1
    mp_integer subobject_end = -1;
    if(
      target.has_value() && target->designated &&
      target->subobject_size.has_value())
    {
      subobject_end = target->subobject_offset + *target->subobject_size;
    }
    const symbolt &function = lookup(model);
    const code_typet &code_type = to_code_type(function.type);
    side_effect_expr_function_callt call{
      function.symbol_expr(),
      {typecast_exprt::conditional_cast(
         base->first, code_type.parameters()[0].type()),
       unsigned_constant(base->second, code_type.parameters()[1].type()),
       unsigned_constant(subobject_end, code_type.parameters()[2].type()),
       from_integer(type, code_type.parameters()[3].type())},
      code_type.return_type(),
      source_location};
    result = typecast_exprt::conditional_cast(call, size_type());
  }
  else
    result = side_effect_expr_nondett{size_type(), source_location};

  result.add_source_location() = source_location;
  result.add(ID_C_constant_expression_value) = front_end_answer;
  if(dynamic)
    result.set(ID_C_dynamic, true);
  return result;
}
