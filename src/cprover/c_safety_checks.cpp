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
#include <util/config.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/pointer_predicates.h>
#include <util/string_constant.h>

#include <goto-programs/goto_model.h>

#include <ansi-c/expr2c.h>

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

/// Adds an assertion that the signed operation \p expr, i.e., a (possibly
/// n-ary) addition, subtraction, or multiplication, does not overflow.
/// For n-ary operations, each partial result is checked.
static void signed_overflow_checks(
  const exprt &expr,
  const exprt::operandst &guards,
  const namespacet &ns,
  goto_programt &dest)
{
  PRECONDITION(expr.operands().size() >= 2);

  const char *operation = expr.id() == ID_plus    ? "+"
                          : expr.id() == ID_minus ? "-"
                                                  : "*";

  exprt partial = expr.operands().front();

  for(std::size_t i = 1; i < expr.operands().size(); i++)
  {
    const auto &op = expr.operands()[i];
    exprt overflow = expr.id() == ID_plus
                       ? static_cast<exprt>(plus_overflow_exprt(partial, op))
                     : expr.id() == ID_minus
                       ? static_cast<exprt>(minus_overflow_exprt(partial, op))
                       : static_cast<exprt>(mult_overflow_exprt(partial, op));

    auto source_location = expr.source_location();
    source_location.set_property_class("overflow");
    source_location.set_comment(
      std::string("arithmetic overflow on signed ") + operation + " in " +
      expr2c(expr, ns));
    dest.add(goto_programt::make_assertion(
      guard(guards, not_exprt(overflow)), source_location));

    partial = binary_exprt(partial, expr.id(), op, expr.type());
  }
}

/// Adds an assertion that the signed left shift \p expr does not overflow,
/// i.e., that no non-zero bit is shifted out (or into the sign bit, for the
/// C standards that make this undefined), as cbmc's
/// --signed-overflow-check does. Shifts of negative values and shifts by
/// distances out of range are not overflows; these are subject to
/// --undefined-shift-check.
static void signed_shl_overflow_check(
  const shl_exprt &expr,
  const exprt::operandst &guards,
  const namespacet &ns,
  goto_programt &dest)
{
  const auto &op = expr.op();
  const auto &op_type = to_signedbv_type(expr.type());
  const auto op_width = op_type.get_width();
  const auto &distance = expr.distance();
  const auto &distance_type = distance.type();

  const exprt neg_value_shift =
    binary_relation_exprt(op, ID_lt, from_integer(0, op_type));

  const exprt neg_dist_shift =
    distance_type.id() == ID_unsignedbv
      ? static_cast<exprt>(false_exprt())
      : static_cast<exprt>(binary_relation_exprt(
          distance, ID_lt, from_integer(0, distance_type)));

  const exprt dist_too_large = binary_relation_exprt(
    distance, ID_gt, from_integer(op_width, distance_type));

  const exprt op_zero = equal_exprt(op, from_integer(0, op_type));

  auto new_type = op_type;
  new_type.set_width(op_width * 2);

  const exprt op_ext_shifted =
    shl_exprt(typecast_exprt(op, new_type), distance);

  // 1 << 31 (for 32-bit int) is undefined in C99 and C11
  const bool allow_shift_into_sign_bit =
    config.ansi_c.c_standard != configt::ansi_ct::c_standardt::C99 &&
    config.ansi_c.c_standard != configt::ansi_ct::c_standardt::C11;

  const std::size_t number_of_top_bits =
    allow_shift_into_sign_bit ? op_width : op_width + 1;

  const exprt top_bits = extractbits_exprt(
    op_ext_shifted,
    new_type.get_width() - number_of_top_bits,
    unsignedbv_typet(number_of_top_bits));

  const exprt top_bits_zero =
    equal_exprt(top_bits, from_integer(0, top_bits.type()));

  auto source_location = expr.find_source_location();
  source_location.set_property_class("overflow");
  source_location.set_comment(
    "arithmetic overflow on signed shl in " + expr2c(expr, ns));
  dest.add(goto_programt::make_assertion(
    guard(
      guards,
      disjunction(
        {neg_value_shift,
         neg_dist_shift,
         dist_too_large,
         op_zero,
         top_bits_zero})),
    source_location));
}

/// Adds the assertions that the shift \p expr is defined, as cbmc's
/// --undefined-shift-check does.
static void undefined_shift_checks(
  const shift_exprt &expr,
  const exprt::operandst &guards,
  const namespacet &ns,
  goto_programt &dest)
{
  auto add_property = [&](exprt condition, const std::string &comment)
  {
    auto source_location = expr.find_source_location();
    source_location.set_property_class("undefined-shift");
    source_location.set_comment(comment + " in " + expr2c(expr, ns));
    dest.add(goto_programt::make_assertion(
      guard(guards, std::move(condition)), source_location));
  };

  const auto &distance_type = expr.distance().type();

  if(distance_type.id() == ID_signedbv)
  {
    add_property(
      binary_relation_exprt(
        expr.distance(), ID_ge, from_integer(0, distance_type)),
      "shift distance is negative");
  }

  const auto &op_type = expr.op().type();

  if(op_type.id() == ID_unsignedbv || op_type.id() == ID_signedbv)
  {
    add_property(
      binary_relation_exprt(
        expr.distance(),
        ID_lt,
        from_integer(to_bitvector_type(op_type).get_width(), distance_type)),
      "shift distance too large");

    if(op_type.id() == ID_signedbv && expr.id() == ID_shl)
    {
      add_property(
        binary_relation_exprt(expr.op(), ID_ge, from_integer(0, op_type)),
        "shift operand is negative");
    }
  }
}

/// Adds the assertions that \p pointer may be used for a read or write access
/// of \p size bytes.
///
/// By default, this is a single assertion of class \p property_class, which
/// does not tell why it fails.  With
/// c_safety_checks_optionst::pointer_check_details, three assertions are
/// added instead, which, together, are equivalent: the pointer is not NULL,
/// the object it points to is live (i.e., not freed or out of scope), and
/// the access is within the bounds of the object (and the object is
/// writeable, for writes).
/// \param options: the options of the checks
/// \param guards: the conditions under which the access takes place
/// \param pointer: the pointer that is accessed
/// \param size: the number of bytes accessed
/// \param id: either ID_r_ok or ID_w_ok
/// \param source_location: the location of the access
/// \param property_class: the class of the single assertion
/// \param subject: describes the pointer for the property comment
/// \param single_comment: the comment of the single assertion
/// \param dest: the assertions are added here
static void pointer_ok_assertions(
  const c_safety_checks_optionst &options,
  const exprt::operandst &guards,
  const exprt &pointer,
  const exprt &size,
  const irep_idt &id,
  const source_locationt &source_location,
  const irep_idt &property_class,
  const std::string &subject,
  const std::string &single_comment,
  goto_programt &dest)
{
  auto add = [&](exprt condition, const irep_idt &cls, std::string comment)
  {
    auto location = source_location;
    location.set_property_class(cls);
    location.set_comment(comment);
    dest.add(goto_programt::make_assertion(guard(guards, condition), location));
  };

  auto ok = r_or_w_ok_exprt(id, pointer, size);
  ok.add_source_location() = source_location;

  if(!options.pointer_check_details)
  {
    add(std::move(ok), property_class, single_comment);
    return;
  }

  // The null object includes pointers that were computed from NULL, e.g.,
  // NULL + 3, which are not equal to NULL.
  auto is_null = null_object(pointer);
  auto live = live_object_exprt(pointer);

  // A live object is not NULL, which the solver knows as an axiom of
  // live_object, but not in terms of the null object.
  add(
    or_exprt(live, not_exprt(is_null)),
    "null-pointer",
    subject + " is not NULL");
  add(
    or_exprt(is_null, live),
    "pointer-lifetime",
    subject + " points to a live object");
  add(
    implies_exprt(live, std::move(ok)),
    "pointer-bounds",
    subject + " is within the bounds of its object" +
      (id == ID_w_ok ? " and writeable" : ""));
}

/// Looks through typecasts and address computations of the first element
/// for a string constant.
/// \return the string constant, or nullptr if \p expr is not one
static const string_constantt *find_string_constant(const exprt &expr)
{
  const exprt *e = &expr;

  while(e->id() == ID_typecast || e->id() == ID_address_of ||
        e->id() == ID_index || e->id() == ID_element_address)
  {
    e = &e->operands().front();
  }

  if(e->id() == ID_string_constant)
    return &to_string_constant(*e);
  else
    return nullptr;
}

/// Computes the number of bytes that a call of sprintf with format string
/// \p format writes, not including the terminating zero.
/// \param format: the format string, which must be a string constant
/// \param arguments: the arguments of the call after the format string
/// \return the number of bytes, or nothing if the format string uses a
///   conversion other than %s and %%
static std::optional<exprt>
sprintf_output_size(const exprt &format, const exprt::operandst &arguments)
{
  const auto string_constant = find_string_constant(format);

  if(string_constant == nullptr)
    return {};

  const std::string &text = id2string(string_constant->value());

  exprt size = from_integer(0, size_type());
  std::size_t next_argument = 0;

  for(std::size_t i = 0; i < text.size(); i++)
  {
    if(text[i] != '%')
    {
      size = plus_exprt(size, from_integer(1, size_type()));
    }
    else if(i + 1 < text.size() && text[i + 1] == '%')
    {
      size = plus_exprt(size, from_integer(1, size_type()));
      i++;
    }
    else if(
      i + 1 < text.size() && text[i + 1] == 's' &&
      next_argument < arguments.size() &&
      arguments[next_argument].type().id() == ID_pointer)
    {
      const auto &argument = arguments[next_argument];
      const auto argument_constant = find_string_constant(argument);
      exprt length = cstrlen_exprt(argument, size_type());
      if(argument_constant != nullptr)
      {
        const std::string &value = id2string(argument_constant->value());
        length =
          from_integer(std::min(value.find('\0'), value.size()), size_type());
      }
      size = plus_exprt(size, length);
      next_argument++;
      i++;
    }
    else
      return {}; // unsupported conversion
  }

  return size;
}

/// Determines which of the arguments of a printf-style function are read as
/// C strings, i.e., are given for a %s conversion.
/// \param format: the format string, which must be a string constant
/// \param arguments: the arguments after the format string
/// \return the arguments that are read as C strings, or nothing if the
///   format is not a string constant
static std::optional<exprt::operandst>
printf_string_arguments(const exprt &format, const exprt::operandst &arguments)
{
  const auto string_constant = find_string_constant(format);

  if(string_constant == nullptr)
    return {};

  const std::string &text = id2string(string_constant->value());
  exprt::operandst result;
  std::size_t next_argument = 0;

  for(std::size_t i = 0; i < text.size(); i++)
  {
    if(text[i] != '%')
      continue;

    i++;

    // flags, field width, precision, and length modifiers
    while(i < text.size() &&
          std::string("-+ #0123456789.*hlLqjzt'").find(text[i]) !=
            std::string::npos)
    {
      if(text[i] == '*')
        next_argument++;
      i++;
    }

    if(i >= text.size())
      break;

    const char conversion = text[i];

    if(conversion == '%')
      continue;

    if(next_argument >= arguments.size())
      break;

    if(conversion == 's' && arguments[next_argument].type().id() == ID_pointer)
      result.push_back(arguments[next_argument]);

    next_argument++;
  }

  return result;
}

/// Adds the checks for calls of library functions that read or write memory
/// regions given by their arguments: memcpy, memmove, strcpy, strncpy,
/// strcat, sprintf, snprintf, fgets, fread, and fwrite, and the checks that
/// the arguments for %s of printf, fprintf, dprintf, sprintf and snprintf,
/// and the arguments of puts and fputs, are C strings.
/// \param options: the options of the checks
/// \param call: the function call instruction
/// \param identifier: the name of the function called
/// \param dest: the assertions are added here
/// \return true iff \p identifier is a function that has been dealt with
static bool library_call_checks(
  const c_safety_checks_optionst &options,
  const goto_programt::instructiont &call,
  const irep_idt &identifier,
  goto_programt &dest)
{
  const auto &arguments = call.call_arguments();
  const auto &location = call.source_location();
  const auto size_type = ::size_type();

  auto is_pointer = [&arguments](std::size_t i)
  { return arguments.size() > i && arguments[i].type().id() == ID_pointer; };

  auto as_size = [&size_type](const exprt &e)
  { return typecast_exprt::conditional_cast(e, size_type); };

  auto cstring_source = [&](const exprt &source, const std::string &function)
  {
    auto source_location = location;
    source_location.set_property_class(function);
    source_location.set_comment(function + " source must be C string");
    dest.add(
      goto_programt::make_assertion(is_cstring_exprt(source), source_location));
  };

  auto one_plus = [&size_type](exprt e)
  { return plus_exprt(std::move(e), from_integer(1, size_type)); };

  auto string_argument = [&](const exprt &argument, const std::string &what)
  {
    // variadic arguments need not have type char *
    const auto pointer =
      typecast_exprt::conditional_cast(argument, pointer_type(char_type()));
    // With details, report NULL and dangling pointers separately.
    if(options.pointer_check_details)
    {
      pointer_ok_assertions(
        options,
        {},
        pointer,
        from_integer(1, size_type),
        ID_r_ok,
        location,
        identifier,
        what,
        "",
        dest);
    }
    auto source_location = location;
    source_location.set_property_class(identifier);
    source_location.set_comment(what + " must be C string");
    dest.add(goto_programt::make_assertion(
      is_cstring_exprt(pointer), source_location));
  };

  // printf-style functions read the arguments for %s as C strings
  std::optional<std::size_t> format_index;

  if(identifier == "printf")
    format_index = 0;
  else if(identifier == "fprintf" || identifier == "dprintf")
    format_index = 1;
  else if(identifier == "sprintf")
    format_index = 1;
  else if(identifier == "snprintf")
    format_index = 2;

  if(format_index.has_value() && is_pointer(*format_index))
  {
    const exprt::operandst variadic(
      arguments.begin() + *format_index + 1, arguments.end());
    const auto strings =
      printf_string_arguments(arguments[*format_index], variadic);
    if(strings.has_value())
    {
      for(const auto &string : *strings)
        string_argument(string, id2string(identifier) + " argument");
    }
  }

  if((identifier == "puts" || identifier == "fputs") && is_pointer(0))
  {
    string_argument(arguments[0], id2string(identifier) + " argument");
    return true;
  }

  if(
    (identifier == "memcpy" || identifier == "memmove") && is_pointer(0) &&
    is_pointer(1) && arguments.size() == 3)
  {
    const auto size = as_size(arguments[2]);
    const auto function = id2string(identifier);
    pointer_ok_assertions(
      options,
      {},
      arguments[0],
      size,
      ID_w_ok,
      location,
      identifier,
      function + " destination",
      function + " destination must be valid",
      dest);
    pointer_ok_assertions(
      options,
      {},
      arguments[1],
      size,
      ID_r_ok,
      location,
      identifier,
      function + " source",
      function + " source must be valid",
      dest);
    return true;
  }
  else if(identifier == "strcpy" && is_pointer(0) && is_pointer(1))
  {
    cstring_source(arguments[1], "strcpy");
    pointer_ok_assertions(
      options,
      {},
      arguments[0],
      one_plus(cstrlen_exprt(arguments[1], size_type)),
      ID_w_ok,
      location,
      "strcpy",
      "strcpy destination",
      "strcpy destination must be large enough",
      dest);
    return true;
  }
  else if(identifier == "strcat" && is_pointer(0) && is_pointer(1))
  {
    cstring_source(arguments[0], "strcat");
    cstring_source(arguments[1], "strcat");
    auto end_of_destination =
      plus_exprt(arguments[0], cstrlen_exprt(arguments[0], size_type));
    pointer_ok_assertions(
      options,
      {},
      end_of_destination,
      one_plus(cstrlen_exprt(arguments[1], size_type)),
      ID_w_ok,
      location,
      "strcat",
      "strcat destination",
      "strcat destination must be large enough",
      dest);
    return true;
  }
  else if(
    identifier == "strncpy" && is_pointer(0) && is_pointer(1) &&
    arguments.size() == 3)
  {
    pointer_ok_assertions(
      options,
      {},
      arguments[0],
      as_size(arguments[2]),
      ID_w_ok,
      location,
      "strncpy",
      "strncpy destination",
      "strncpy destination must be valid",
      dest);
    return true;
  }
  else if(identifier == "sprintf" && is_pointer(0) && is_pointer(1))
  {
    const exprt::operandst variadic(arguments.begin() + 2, arguments.end());
    const auto output_size = sprintf_output_size(arguments[1], variadic);
    if(output_size.has_value())
    {
      pointer_ok_assertions(
        options,
        {},
        arguments[0],
        one_plus(*output_size),
        ID_w_ok,
        location,
        "sprintf",
        "sprintf destination",
        "sprintf destination must be large enough",
        dest);
    }
    return true;
  }
  else if(identifier == "snprintf" && is_pointer(0) && arguments.size() >= 3)
  {
    // the destination must be valid for n bytes, unless n is zero
    const auto n = as_size(arguments[1]);
    pointer_ok_assertions(
      options,
      {notequal_exprt(n, from_integer(0, size_type))},
      arguments[0],
      n,
      ID_w_ok,
      location,
      "snprintf",
      "snprintf destination",
      "snprintf destination must be valid",
      dest);
    return true;
  }
  else if(identifier == "fgets" && is_pointer(0) && arguments.size() == 3)
  {
    const auto n = as_size(arguments[1]);
    pointer_ok_assertions(
      options,
      {notequal_exprt(n, from_integer(0, size_type))},
      arguments[0],
      n,
      ID_w_ok,
      location,
      "fgets",
      "fgets destination",
      "fgets destination must be valid",
      dest);
    return true;
  }
  else if(
    (identifier == "fread" || identifier == "fwrite") && is_pointer(0) &&
    arguments.size() == 4)
  {
    const auto size = mult_exprt(as_size(arguments[1]), as_size(arguments[2]));
    const auto function = id2string(identifier);
    const bool write = identifier == "fread"; // fread writes the buffer
    pointer_ok_assertions(
      options,
      {},
      arguments[0],
      size,
      write ? ID_w_ok : ID_r_ok,
      location,
      identifier,
      function + " buffer",
      function + " buffer must be valid",
      dest);
    return true;
  }

  return format_index.has_value();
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
  else if(expr.id() == ID_and)
  {
    auto new_guards = guards;
    for(auto &op : expr.operands())
    {
      c_safety_checks_rec(
        f, options, new_guards, op, access_type, ns, dest); // rec. call
      new_guards.push_back(op);
    }
    return;
  }
  else if(expr.id() == ID_or)
  {
    auto new_guards = guards;
    for(auto &op : expr.operands())
    {
      c_safety_checks_rec(
        f, options, new_guards, op, access_type, ns, dest); // rec. call
      new_guards.push_back(not_exprt(op));
    }
    return;
  }
  else if(expr.id() == ID_if)
  {
    const auto &if_expr = to_if_expr(expr);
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

  if(expr.id() == ID_dereference && options.pointer_check)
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
        auto pointer = to_dereference_expr(expr).pointer();
        auto pointer_text = expr2c(pointer, ns);
        pointer_ok_assertions(
          options,
          guards,
          pointer,
          size,
          access_type == access_typet::W ? ID_w_ok : ID_r_ok,
          expr.source_location(),
          "pointer",
          "pointer " + pointer_text,
          "pointer " + pointer_text + " safe",
          dest);
      }
    }
  }
  else if(
    options.signed_overflow_check &&
    (expr.id() == ID_plus || expr.id() == ID_minus || expr.id() == ID_mult) &&
    expr.type().id() == ID_signedbv)
  {
    signed_overflow_checks(expr, guards, ns, dest);
  }
  else if(
    options.signed_overflow_check && expr.id() == ID_unary_minus &&
    expr.type().id() == ID_signedbv &&
    !to_unary_minus_expr(expr).op().is_constant())
  {
    auto condition =
      not_exprt(unary_minus_overflow_exprt(to_unary_minus_expr(expr).op()));
    auto source_location = expr.source_location();
    source_location.set_property_class("overflow");
    source_location.set_comment(
      "arithmetic overflow on signed unary minus in " + expr2c(expr, ns));
    dest.add(
      goto_programt::make_assertion(guard(guards, condition), source_location));
  }
  else if(expr.id() == ID_div)
  {
    const auto &div_expr = to_div_expr(expr);

    if(options.signed_overflow_check && expr.type().id() == ID_signedbv)
    {
      // undefined for INT_MIN/-1
      auto condition = not_exprt(and_exprt(
        equal_exprt(
          div_expr.dividend(), to_signedbv_type(expr.type()).smallest_expr()),
        equal_exprt(div_expr.divisor(), from_integer(-1, expr.type()))));
      auto source_location = expr.source_location();
      source_location.set_property_class("overflow");
      source_location.set_comment(
        "arithmetic overflow on signed division in " + expr2c(expr, ns));
      dest.add(goto_programt::make_assertion(
        guard(guards, condition), source_location));
    }

    if(
      !options.div_by_zero_check || (div_expr.divisor().is_constant() &&
                                     to_constant_expr(div_expr.divisor()) != 0))
    {
    }
    else
    {
      auto zero = from_integer(0, div_expr.type());
      auto condition = implies_exprt(
        conjunction(guards), notequal_exprt(div_expr.divisor(), zero));
      auto source_location = expr.source_location();
      condition.add_source_location() = expr.source_location();
      source_location.set_property_class("division-by-zero");
      source_location.set_comment("division by zero in " + expr2c(expr, ns));
      dest.add(goto_programt::make_assertion(
        guard(guards, condition), source_location));
    }
  }
  else if(expr.id() == ID_mod || expr.id() == ID_floor_mod)
  {
    // mod_exprt or floor_mod_exprt
    const auto &mod_expr = to_binary_expr(expr);
    const exprt &divisor = mod_expr.op1();
    if(
      !options.div_by_zero_check ||
      (divisor.is_constant() && to_constant_expr(divisor) != 0))
    {
    }
    else
    {
      auto zero = from_integer(0, mod_expr.type());
      auto condition = notequal_exprt(divisor, zero);
      auto source_location = expr.source_location();
      condition.add_source_location() = expr.source_location();
      source_location.set_property_class("division-by-zero");
      source_location.set_comment("division by zero in " + expr2c(expr, ns));
      dest.add(goto_programt::make_assertion(
        guard(guards, condition), source_location));
    }
  }
  else if(expr.id() == ID_shl || expr.id() == ID_ashr || expr.id() == ID_lshr)
  {
    const auto &shift_expr = to_shift_expr(expr);

    if(options.undefined_shift_check)
      undefined_shift_checks(shift_expr, guards, ns, dest);

    if(
      options.signed_overflow_check && expr.id() == ID_shl &&
      expr.type().id() == ID_signedbv)
    {
      signed_shl_overflow_check(to_shl_expr(expr), guards, ns, dest);
    }
  }
  else if(expr.id() == ID_index && options.bounds_check)
  {
    const auto &index_expr = to_index_expr(expr);
    auto zero = from_integer(0, index_expr.index().type());
    auto size = typecast_exprt::conditional_cast(
      index_array_size(index_expr.array().type()), index_expr.index().type());
    auto condition = and_exprt(
      binary_relation_exprt(zero, ID_le, index_expr.index()),
      binary_relation_exprt(size, ID_gt, index_expr.index()));
    // 'index' may not have a source location, e.g., when implicitly
    // taking the address of an array.
    auto source_location = expr.find_source_location();
    condition.add_source_location() = expr.source_location();
    source_location.set_property_class("array bounds");
    source_location.set_comment("array bounds in " + expr2c(expr, ns));
    dest.add(
      goto_programt::make_assertion(guard(guards, condition), source_location));
  }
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
    if(it->is_assign())
    {
      c_safety_checks(f, options, it->assign_lhs(), access_typet::W, ns, dest);
      c_safety_checks(f, options, it->assign_rhs(), access_typet::R, ns, dest);
    }
    else if(it->is_function_call())
    {
      c_safety_checks(f, options, it->call_lhs(), access_typet::W, ns, dest);
      c_safety_checks(
        f, options, it->call_function(), access_typet::R, ns, dest);
      for(const auto &argument : it->call_arguments())
        c_safety_checks(f, options, argument, access_typet::R, ns, dest);
    }
    else
    {
      it->apply(
        [&f, &options, &ns, &dest](const exprt &expr)
        { c_safety_checks(f, options, expr, access_typet::R, ns, dest); });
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
            if(options.pointer_check_details)
            {
              pointer_ok_assertions(
                options,
                {},
                p1,
                size,
                ID_r_ok,
                it->source_location(),
                "memcmp",
                "memcmp first region",
                "",
                dest);
              pointer_ok_assertions(
                options,
                {},
                p2,
                size,
                ID_r_ok,
                it->source_location(),
                "memcmp",
                "memcmp second region",
                "",
                dest);
            }
            else
            {
              auto condition =
                and_exprt(r_ok_exprt(p1, size), r_ok_exprt(p2, size));
              auto source_location = it->source_location();
              source_location.set_property_class("memcmp");
              source_location.set_comment("memcmp regions must be valid");
              dest.add(
                goto_programt::make_assertion(condition, source_location));
            }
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
            pointer_ok_assertions(
              options,
              {},
              p,
              size,
              ID_r_ok,
              it->source_location(),
              "memchr",
              "memchr source",
              "memchr source must be valid",
              dest);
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
            pointer_ok_assertions(
              options,
              {},
              pointer,
              size,
              ID_w_ok,
              it->source_location(),
              "memset",
              "memset destination",
              "memset destination must be valid",
              dest);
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
        else if(library_call_checks(options, *it, identifier, dest))
        {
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
            pointer_ok_assertions(
              options,
              {},
              pointer,
              size,
              ID_w_ok,
              it->source_location(),
              "memset",
              "memset destination",
              "memset destination must be valid",
              dest);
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
    c_safety_checks(f, options, ns);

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
