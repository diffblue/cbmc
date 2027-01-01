/*******************************************************************\

Module: Checks for Errors in C/C++ Programs

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Checks for Errors in C/C++ Programs

#include "c_safety_checks.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/c_types.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/pointer_predicates.h>
#include <util/simplify_expr.h>

#include <goto-programs/goto_model.h>

#include <ansi-c/expr2c.h>
#include <ansi-c/goto-conversion/goto_check_c.h>

#include <map>
#include <vector>

#include "c_library.h"

exprt index_array_size(const typet &type)
{
  if(type.id() == ID_array)
    return to_array_type(type).size();
  else if(type.id() == ID_vector)
    return to_vector_type(type).size();
  else
    PRECONDITION(false);
}

enum class access_typet
{
  R,
  W
};

void c_safety_checks_rec(
  goto_functionst::function_mapt::value_type &,
  const c_safety_checks_optionst &,
  const exprt::operandst &guards,
  const exprt &,
  access_typet,
  const namespacet &,
  goto_programt &);

void c_safety_checks_address_rec(
  goto_functionst::function_mapt::value_type &f,
  const c_safety_checks_optionst &options,
  const exprt::operandst &guards,
  const exprt &expr,
  const namespacet &ns,
  goto_programt &dest)
{
  if(expr.id() == ID_index)
  {
    const auto &index_expr = to_index_expr(expr);
    c_safety_checks_address_rec(
      f, options, guards, index_expr.array(), ns, dest);
    c_safety_checks_rec(
      f, options, guards, index_expr.index(), access_typet::R, ns, dest);
  }
  else if(expr.id() == ID_member)
  {
    c_safety_checks_address_rec(
      f, options, guards, to_member_expr(expr).struct_op(), ns, dest);
  }
}

static exprt guard(const exprt::operandst &guards, exprt cond)
{
  if(guards.empty())
    return cond;
  else
    return implies_exprt(conjunction(guards), std::move(cond));
}

/// Adds an assertion of each of the \p properties of \p expr, which
/// goto_check_c's condition builders return, with the property class and
/// description that cbmc uses. As in goto_check_c, the conditions are
/// simplified, and properties that are trivially true are dropped.
/// \param properties: the properties to be asserted
/// \param expr: the checked expression
/// \param guards: the conditions under which \p expr is evaluated
/// \param ns: the namespace
/// \param dest: the program to which the assertions are added
static void add_properties(
  const goto_check_c_propertiest &properties,
  const exprt &expr,
  const exprt::operandst &guards,
  const namespacet &ns,
  goto_programt &dest)
{
  for(const auto &property : properties)
  {
    exprt condition = simplify_expr(property.condition, ns);

    if(condition == true)
      continue;

    auto source_location = expr.find_source_location();
    source_location.set_property_class(property.property_class);
    source_location.set_comment(
      property.description + " in " + expr2c(expr, ns));
    dest.add(goto_programt::make_assertion(
      guard(guards, std::move(condition)), source_location));
  }
}

/// Adds the assertions that the signed operation \p expr does not
/// overflow, as cbmc's --signed-overflow-check does: +, -, *, / and unary
/// minus, % (INT_MIN % -1), and <<. Pointer differences are not checked.
/// \param f: the function that contains \p expr, whose mode decides when
///   a signed left shift overflows
/// \param expr: the checked expression
/// \param guards: the conditions under which \p expr is evaluated
/// \param ns: the namespace
/// \param dest: the program to which the assertions are added
static void signed_overflow_check(
  const goto_functionst::function_mapt::value_type &f,
  const exprt &expr,
  const exprt::operandst &guards,
  const namespacet &ns,
  goto_programt &dest)
{
  if(expr.type().id() != ID_signedbv)
    return;

  if(
    expr.id() == ID_plus || expr.id() == ID_minus || expr.id() == ID_mult ||
    expr.id() == ID_div || expr.id() == ID_unary_minus || expr.id() == ID_shl)
  {
    // the mode decides when a signed left shift overflows
    const irep_idt &mode = ns.lookup(f.first).mode;
    add_properties(
      integer_overflow_properties(expr, mode), expr, guards, ns, dest);
  }
  else if(expr.id() == ID_mod)
  {
    // not ID_floor_mod, whose result for INT_MIN and -1 is 0
    add_properties(
      mod_overflow_properties(to_mod_expr(expr)), expr, guards, ns, dest);
  }
}

/// Adds the checks of the operands of the conjunction or disjunction
/// \p expr, each guarded by the operands before it, as the operands are
/// evaluated from left to right and only as far as needed.
/// \param f: the function that contains \p expr
/// \param options: the checks to add
/// \param guards: the conditions under which \p expr is evaluated
/// \param expr: an and_exprt or or_exprt
/// \param access_type: whether \p expr is read or written
/// \param ns: the namespace
/// \param dest: the program to which the checks are added
static void c_safety_checks_logical_op(
  goto_functionst::function_mapt::value_type &f,
  const c_safety_checks_optionst &options,
  const exprt::operandst &guards,
  const exprt &expr,
  access_typet access_type,
  const namespacet &ns,
  goto_programt &dest)
{
  PRECONDITION(expr.id() == ID_and || expr.id() == ID_or);

  auto new_guards = guards;
  for(auto &op : expr.operands())
  {
    c_safety_checks_rec(
      f, options, new_guards, op, access_type, ns, dest); // rec. call

    if(expr.id() == ID_and)
      new_guards.push_back(op);
    else
      new_guards.push_back(not_exprt(op));
  }
}

/// Adds the checks of the condition and, guarded by the condition or its
/// negation, of the two cases of \p if_expr.
/// \param f: the function that contains \p if_expr
/// \param options: the checks to add
/// \param guards: the conditions under which \p if_expr is evaluated
/// \param if_expr: the conditional expression
/// \param access_type: whether the cases are read or written
/// \param ns: the namespace
/// \param dest: the program to which the checks are added
static void c_safety_checks_if(
  goto_functionst::function_mapt::value_type &f,
  const c_safety_checks_optionst &options,
  const exprt::operandst &guards,
  const if_exprt &if_expr,
  access_typet access_type,
  const namespacet &ns,
  goto_programt &dest)
{
  c_safety_checks_rec(
    f,
    options,
    guards,
    if_expr.cond(),
    access_typet::R,
    ns,
    dest); // rec. call
  auto new_guards = guards;
  new_guards.push_back(if_expr.cond());
  c_safety_checks_rec(
    f,
    options,
    new_guards,
    if_expr.true_case(),
    access_type,
    ns,
    dest); // rec. call
  new_guards.pop_back();
  new_guards.push_back(not_exprt(if_expr.cond()));
  c_safety_checks_rec(
    f,
    options,
    new_guards,
    if_expr.false_case(),
    access_type,
    ns,
    dest); // rec. call
}

/// Adds the assertion that the dereference \p expr accesses memory that may
/// be read or written, as requested by \p access_type.
/// \param expr: the dereference
/// \param access_type: whether \p expr is read or written
/// \param guards: the conditions under which \p expr is evaluated
/// \param ns: the namespace
/// \param dest: the program to which the assertion is added
static void pointer_check(
  const dereference_exprt &expr,
  access_typet access_type,
  const exprt::operandst &guards,
  const namespacet &ns,
  goto_programt &dest)
{
  if(expr.type().id() == ID_code)
  {
    // dealt with elsewhere
  }
  else
  {
    auto size_opt = pointer_offset_size(expr.type(), ns);
    if(size_opt.has_value())
    {
      auto size = from_integer(*size_opt, size_type());
      auto pointer = expr.pointer();
      auto condition = r_or_w_ok_exprt(
        access_type == access_typet::W ? ID_w_ok : ID_r_ok, pointer, size);
      condition.add_source_location() = expr.source_location();
      auto assertion_source_location = expr.source_location();
      assertion_source_location.set_property_class("pointer");
      auto pointer_text = expr2c(pointer, ns);
      assertion_source_location.set_comment(
        "pointer " + pointer_text + " safe");
      dest.add(goto_programt::make_assertion(
        guard(guards, condition), assertion_source_location));
    }
  }
}

/// Adds the assertion that the divisor of \p div_expr is not zero, unless
/// it is a non-zero constant.
/// \param div_expr: the division
/// \param guards: the conditions under which \p div_expr is evaluated
/// \param ns: the namespace
/// \param dest: the program to which the assertion is added
static void div_by_zero_check(
  const div_exprt &div_expr,
  const exprt::operandst &guards,
  const namespacet &ns,
  goto_programt &dest)
{
  if(
    div_expr.divisor().is_constant() &&
    to_constant_expr(div_expr.divisor()) != 0)
  {
  }
  else
  {
    auto zero = from_integer(0, div_expr.type());
    auto condition = implies_exprt(
      conjunction(guards), notequal_exprt(div_expr.divisor(), zero));
    auto source_location = div_expr.source_location();
    condition.add_source_location() = div_expr.source_location();
    source_location.set_property_class("division-by-zero");
    source_location.set_comment("division by zero in " + expr2c(div_expr, ns));
    dest.add(
      goto_programt::make_assertion(guard(guards, condition), source_location));
  }
}

/// Adds the assertion that the divisor of \p mod_expr, a mod_exprt or
/// floor_mod_exprt, is not zero, unless it is a non-zero constant.
/// \param mod_expr: the remainder operation
/// \param guards: the conditions under which \p mod_expr is evaluated
/// \param ns: the namespace
/// \param dest: the program to which the assertion is added
static void mod_by_zero_check(
  const binary_exprt &mod_expr,
  const exprt::operandst &guards,
  const namespacet &ns,
  goto_programt &dest)
{
  const exprt &divisor = mod_expr.op1();
  if(divisor.is_constant() && to_constant_expr(divisor) != 0)
  {
  }
  else
  {
    auto zero = from_integer(0, mod_expr.type());
    auto condition = notequal_exprt(divisor, zero);
    auto source_location = mod_expr.source_location();
    condition.add_source_location() = mod_expr.source_location();
    source_location.set_property_class("division-by-zero");
    source_location.set_comment("division by zero in " + expr2c(mod_expr, ns));
    dest.add(
      goto_programt::make_assertion(guard(guards, condition), source_location));
  }
}

/// Adds the assertions that the shift \p expr is defined, as cbmc's
/// --undefined-shift-check does.
/// \param expr: the shift
/// \param guards: the conditions under which \p expr is evaluated
/// \param ns: the namespace
/// \param dest: the program to which the assertions are added
static void undefined_shift_check(
  const shift_exprt &expr,
  const exprt::operandst &guards,
  const namespacet &ns,
  goto_programt &dest)
{
  // undefined_shift_properties reports the shift of an operand that is
  // not an integer, e.g., a vector, as undefined; cbmc lowers vector
  // operations before checking them, cprover does not
  const typet &op_type = expr.op().type();

  if(op_type.id() == ID_signedbv || op_type.id() == ID_unsignedbv)
    add_properties(undefined_shift_properties(expr), expr, guards, ns, dest);
}

/// Adds the assertion that the index of \p index_expr is within the bounds
/// of the array.
/// \param index_expr: the index expression
/// \param guards: the conditions under which \p index_expr is evaluated
/// \param ns: the namespace
/// \param dest: the program to which the assertion is added
static void bounds_check(
  const index_exprt &index_expr,
  const exprt::operandst &guards,
  const namespacet &ns,
  goto_programt &dest)
{
  auto zero = from_integer(0, index_expr.index().type());
  auto size = typecast_exprt::conditional_cast(
    index_array_size(index_expr.array().type()), index_expr.index().type());
  auto condition = and_exprt(
    binary_relation_exprt(zero, ID_le, index_expr.index()),
    binary_relation_exprt(size, ID_gt, index_expr.index()));
  // 'index' may not have a source location, e.g., when implicitly
  // taking the address of an array.
  auto source_location = index_expr.find_source_location();
  condition.add_source_location() = index_expr.source_location();
  source_location.set_property_class("array bounds");
  source_location.set_comment("array bounds in " + expr2c(index_expr, ns));
  dest.add(
    goto_programt::make_assertion(guard(guards, condition), source_location));
}

void c_safety_checks_rec(
  goto_functionst::function_mapt::value_type &f,
  const c_safety_checks_optionst &options,
  const exprt::operandst &guards,
  const exprt &expr,
  access_typet access_type,
  const namespacet &ns,
  goto_programt &dest)
{
  if(expr.id() == ID_address_of)
  {
    c_safety_checks_address_rec(
      f, options, guards, to_address_of_expr(expr).object(), ns, dest);
    return;
  }
  else if(expr.id() == ID_and || expr.id() == ID_or)
  {
    c_safety_checks_logical_op(f, options, guards, expr, access_type, ns, dest);
    return;
  }
  else if(expr.id() == ID_if)
  {
    c_safety_checks_if(
      f, options, guards, to_if_expr(expr), access_type, ns, dest);
    return;
  }
  else if(expr.id() == ID_forall || expr.id() == ID_exists)
  {
    return;
  }

  // now do operands
  for(auto &op : expr.operands())
    c_safety_checks_rec(
      f, options, guards, op, access_type, ns, dest); // rec. call

  if(expr.id() == ID_dereference)
  {
    if(options.pointer_check)
      pointer_check(to_dereference_expr(expr), access_type, guards, ns, dest);
  }
  else if(expr.id() == ID_div)
  {
    if(options.div_by_zero_check)
      div_by_zero_check(to_div_expr(expr), guards, ns, dest);
  }
  else if(expr.id() == ID_mod || expr.id() == ID_floor_mod)
  {
    if(options.div_by_zero_check)
      mod_by_zero_check(to_binary_expr(expr), guards, ns, dest);
  }
  else if(expr.id() == ID_shl || expr.id() == ID_ashr || expr.id() == ID_lshr)
  {
    if(options.undefined_shift_check)
      undefined_shift_check(to_shift_expr(expr), guards, ns, dest);
  }
  else if(expr.id() == ID_index)
  {
    if(options.bounds_check)
      bounds_check(to_index_expr(expr), guards, ns, dest);
  }

  if(options.signed_overflow_check)
    signed_overflow_check(f, expr, guards, ns, dest);
}

void c_safety_checks(
  goto_functionst::function_mapt::value_type &f,
  const c_safety_checks_optionst &options,
  const exprt &expr,
  access_typet access_type,
  const namespacet &ns,
  goto_programt &dest)
{
  c_safety_checks_rec(f, options, {}, expr, access_type, ns, dest);
}

/// Returns \p options as changed by the named-check pragmas of
/// \p source_location, in the same way as goto_check_c: `enable:X` and
/// `disable:X`, which `#pragma CPROVER check enable/disable` adds, turn check
/// X on or off, and `checked:X`, which goto_check_c adds to the
/// instructions it has instrumented, turns it off.
/// \param options: the checks selected on the command line
/// \param source_location: the location of an instruction
/// \return the checks to add for the instruction
static c_safety_checks_optionst apply_check_pragmas(
  c_safety_checks_optionst options,
  const source_locationt &source_location)
{
  static const std::map<std::string, bool c_safety_checks_optionst::*> checks =
    {{"bounds-check", &c_safety_checks_optionst::bounds_check},
     {"pointer-check", &c_safety_checks_optionst::pointer_check},
     {"div-by-zero-check", &c_safety_checks_optionst::div_by_zero_check},
     {"signed-overflow-check",
      &c_safety_checks_optionst::signed_overflow_check},
     {"undefined-shift-check",
      &c_safety_checks_optionst::undefined_shift_check}};

  std::vector<bool c_safety_checks_optionst::*> checked;

  for(const auto &pragma : source_location.get_pragmas())
  {
    const std::string &name = id2string(pragma.first);
    const auto colon = name.find(':');
    if(colon == std::string::npos)
      continue;

    const auto check = checks.find(name.substr(colon + 1));
    if(check == checks.end())
      continue;

    const std::string status = name.substr(0, colon);
    if(status == "enable")
      options.*(check->second) = true;
    else if(status == "disable")
      options.*(check->second) = false;
    else if(status == "checked")
      checked.push_back(check->second);
  }

  // checks that goto_check_c has added are not added again
  for(const auto member : checked)
    options.*member = false;

  return options;
}

static exprt offset_is_zero(const exprt &pointer)
{
  auto offset = pointer_offset(pointer);
  auto zero = from_integer(0, offset.type());
  return equal_exprt(std::move(offset), std::move(zero));
}

void c_safety_checks(
  goto_functionst::function_mapt::value_type &f,
  const c_safety_checks_optionst &options,
  const namespacet &ns)
{
  auto &body = f.second.body;
  goto_programt dest;

  for(auto it = body.instructions.begin(); it != body.instructions.end(); it++)
  {
    const auto checks = apply_check_pragmas(options, it->source_location());

    if(it->is_assign())
    {
      c_safety_checks(f, checks, it->assign_lhs(), access_typet::W, ns, dest);
      c_safety_checks(f, checks, it->assign_rhs(), access_typet::R, ns, dest);
    }
    else if(it->is_function_call())
    {
      c_safety_checks(f, checks, it->call_lhs(), access_typet::W, ns, dest);
      c_safety_checks(
        f, checks, it->call_function(), access_typet::R, ns, dest);
      for(const auto &argument : it->call_arguments())
        c_safety_checks(f, checks, argument, access_typet::R, ns, dest);
    }
    else
    {
      it->apply(
        [&f, &checks, &ns, &dest](const exprt &expr)
        { c_safety_checks(f, checks, expr, access_typet::R, ns, dest); });
    }

    if(it->is_function_call())
    {
      const auto &function = it->call_function();
      if(function.id() == ID_symbol)
      {
        const auto &identifier = to_symbol_expr(function).identifier();
        if(identifier == "free")
        {
          if(
            it->call_arguments().size() == 1 &&
            it->call_arguments()[0].type().id() == ID_pointer)
          {
            // Must be 1) dynamically allocated, 2) still alive,
            // 3) have offset zero, or, alternatively, NULL.
            const auto &pointer = it->call_arguments()[0];
            auto condition = or_exprt(
              equal_exprt(
                pointer, null_pointer_exprt(to_pointer_type(pointer.type()))),
              and_exprt(
                live_object_exprt(pointer),
                is_dynamic_object_exprt(pointer),
                offset_is_zero(pointer)));
            auto source_location = it->source_location();
            source_location.set_property_class("free");
            source_location.set_comment(
              "free argument must be valid dynamic object");
            dest.add(goto_programt::make_assertion(condition, source_location));
          }
        }
        else if(identifier == "realloc")
        {
          if(
            it->call_arguments().size() == 2 &&
            it->call_arguments()[0].type().id() == ID_pointer)
          {
            // Must be 1) dynamically allocated, 2) still alive,
            // 3) have offset zero, or, alternatively, NULL.
            const auto &pointer = it->call_arguments()[0];
            auto condition = or_exprt(
              equal_exprt(
                pointer, null_pointer_exprt(to_pointer_type(pointer.type()))),
              and_exprt(
                live_object_exprt(pointer),
                is_dynamic_object_exprt(pointer),
                offset_is_zero(pointer)));
            auto source_location = it->source_location();
            source_location.set_property_class("realloc");
            source_location.set_comment(
              "realloc argument must be valid dynamic object");
            dest.add(goto_programt::make_assertion(condition, source_location));
          }
        }
        else if(identifier == "memcmp")
        {
          if(
            it->call_arguments().size() == 3 &&
            it->call_arguments()[0].type().id() == ID_pointer &&
            it->call_arguments()[1].type().id() == ID_pointer &&
            it->call_arguments()[2].type().id() == ID_unsignedbv)
          {
            // int memcmp(const void *s1, const void *s2, size_t n);
            const auto &p1 = it->call_arguments()[0];
            const auto &p2 = it->call_arguments()[1];
            const auto &size = it->call_arguments()[2];
            auto condition =
              and_exprt(r_ok_exprt(p1, size), r_ok_exprt(p2, size));
            auto source_location = it->source_location();
            source_location.set_property_class("memcmp");
            source_location.set_comment("memcmp regions must be valid");
            dest.add(goto_programt::make_assertion(condition, source_location));
          }
        }
        else if(identifier == "memchr")
        {
          if(
            it->call_arguments().size() == 3 &&
            it->call_arguments()[0].type().id() == ID_pointer &&
            it->call_arguments()[2].type().id() == ID_unsignedbv)
          {
            // void *memchr(const void *, int, size_t);
            const auto &p = it->call_arguments()[0];
            const auto &size = it->call_arguments()[2];
            auto condition = r_ok_exprt(p, size);
            auto source_location = it->source_location();
            source_location.set_property_class("memchr");
            source_location.set_comment("memchr source must be valid");
            dest.add(goto_programt::make_assertion(condition, source_location));
          }
        }
        else if(identifier == "memset")
        {
          if(
            it->call_arguments().size() == 3 &&
            it->call_arguments()[0].type().id() == ID_pointer &&
            it->call_arguments()[2].type().id() == ID_unsignedbv)
          {
            // void *memset(void *b, int c, size_t len);
            const auto &pointer = it->call_arguments()[0];
            const auto &size = it->call_arguments()[2];
            auto condition = w_ok_exprt(pointer, size);
            auto source_location = it->source_location();
            source_location.set_property_class("memset");
            source_location.set_comment("memset destination must be valid");
            dest.add(goto_programt::make_assertion(condition, source_location));
          }
        }
        else if(identifier == "strlen")
        {
          if(
            it->call_arguments().size() == 1 &&
            it->call_arguments()[0].type().id() == ID_pointer)
          {
            const auto &address = it->call_arguments()[0];
            auto condition = is_cstring_exprt(address);
            auto source_location = it->source_location();
            source_location.set_property_class("strlen");
            source_location.set_comment("strlen argument must be C string");
            dest.add(goto_programt::make_assertion(condition, source_location));
          }
        }
        else if(identifier == "__builtin___memset_chk") // clang variant
        {
          if(
            it->call_arguments().size() == 4 &&
            it->call_arguments()[0].type().id() == ID_pointer &&
            it->call_arguments()[2].type().id() == ID_unsignedbv)
          {
            const auto &pointer = it->call_arguments()[0];
            const auto &size = it->call_arguments()[2];
            auto condition = w_ok_exprt(pointer, size);
            auto source_location = it->source_location();
            source_location.set_property_class("memset");
            source_location.set_comment("memset destination must be valid");
            dest.add(goto_programt::make_assertion(condition, source_location));
          }
        }
      }
    }

    std::size_t n = dest.instructions.size();
    if(n != 0)
    {
      body.insert_before_swap(it, dest);
      dest.clear();
      it = std::next(it, n);
    }
  }
}

void c_safety_checks(
  goto_modelt &goto_model,
  const c_safety_checks_optionst &options)
{
  const namespacet ns(goto_model.symbol_table);

  for(auto &f : goto_model.goto_functions.function_map)
  {
    // the models of library functions are trusted
    const symbolt *symbol;
    if(!ns.lookup(f.first, symbol) && is_c_library_function(*symbol))
      continue;

    c_safety_checks(f, options, ns);
  }

  // update the numbering
  goto_model.goto_functions.compute_location_numbers();
}

void no_assertions(goto_functionst::function_mapt::value_type &f)
{
  auto &body = f.second.body;

  for(auto it = body.instructions.begin(); it != body.instructions.end(); it++)
  {
    if(
      it->is_assert() &&
      it->source_location().get_property_class() == ID_assertion)
    {
      it->turn_into_skip();
    }
  }
}

void no_assertions(goto_modelt &goto_model)
{
  for(auto &f : goto_model.goto_functions.function_map)
    no_assertions(f);
}
