/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "smt2_parser.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/floatbv_expr.h>
#include <util/ieee_float.h>
#include <util/invariant.h>
#include <util/mathematical_expr.h>
#include <util/prefix.h>
#include <util/range.h>

#include "smt2_format.h"

#include <numeric>

smt2_tokenizert::tokent smt2_parsert::next_token()
{
  auto token = smt2_tokenizer.next_token();

  if(token == smt2_tokenizert::OPEN)
    parenthesis_level++;
  else if(token == smt2_tokenizert::CLOSE)
    parenthesis_level--;

  return token;
}

void smt2_parsert::skip_to_end_of_list()
{
  while(parenthesis_level > 0)
    if(next_token() == smt2_tokenizert::END_OF_FILE)
      return;
}

void smt2_parsert::command_sequence()
{
  exit = false;

  while(!exit)
  {
    if(smt2_tokenizer.peek() == smt2_tokenizert::END_OF_FILE)
    {
      exit = true;
      return;
    }

    if(next_token() != smt2_tokenizert::OPEN)
      throw error("command must start with '('");

    auto cmd_token = next_token();
    if(cmd_token != smt2_tokenizert::SYMBOL)
    {
      ignore_command();
      throw error("expected symbol as command");
    }

    command(cmd_token.text);

    switch(next_token())
    {
    case smt2_tokenizert::END_OF_FILE:
      throw error(
        "expected closing parenthesis at end of command,"
        " but got EOF");

    case smt2_tokenizert::CLOSE:
      // what we expect
      break;

    case smt2_tokenizert::OPEN:
    case smt2_tokenizert::SYMBOL:
    case smt2_tokenizert::NUMERAL:
    case smt2_tokenizert::STRING_LITERAL:
    case smt2_tokenizert::NONE:
    case smt2_tokenizert::KEYWORD:
      throw error("expected ')' at end of command");
    }
  }
}

void smt2_parsert::ignore_command()
{
  std::size_t parentheses = 0;
  while(true)
  {
    switch(smt2_tokenizer.peek())
    {
    case smt2_tokenizert::OPEN:
      next_token();
      parentheses++;
      break;

    case smt2_tokenizert::CLOSE:
      if(parentheses == 0)
        return; // done

      next_token();
      parentheses--;
      break;

    case smt2_tokenizert::END_OF_FILE:
      throw error("unexpected EOF in command");

    case smt2_tokenizert::SYMBOL:
    case smt2_tokenizert::NUMERAL:
    case smt2_tokenizert::STRING_LITERAL:
    case smt2_tokenizert::NONE:
    case smt2_tokenizert::KEYWORD:
      next_token();
    }
  }
}

exprt::operandst smt2_parsert::operands()
{
  // Fed by the iterative operand collector in expression(): when present,
  // these have already been parsed and we must not read further tokens.
  if(precollected_operands.has_value())
  {
    auto result = std::move(*precollected_operands);
    precollected_operands.reset();
    return result;
  }

  exprt::operandst result;

  while(smt2_tokenizer.peek() != smt2_tokenizert::CLOSE)
    result.push_back(expression());

  next_token(); // eat the ')'

  return result;
}

void smt2_parsert::add_unique_id(irep_idt id, exprt expr)
{
  if(!id_map
        .emplace(
          std::piecewise_construct,
          std::forward_as_tuple(id),
          std::forward_as_tuple(idt::VARIABLE, std::move(expr)))
        .second)
  {
    // id already used
    throw error() << "identifier '" << id << "' defined twice";
  }
}

exprt smt2_parsert::let_expression()
{
  if(next_token() != smt2_tokenizert::OPEN)
    throw error("expected bindings after let");

  std::vector<std::pair<irep_idt, exprt>> bindings;

  while(smt2_tokenizer.peek() == smt2_tokenizert::OPEN)
  {
    next_token();

    auto binding_token = next_token();
    if(binding_token != smt2_tokenizert::SYMBOL)
      throw error("expected symbol in binding");

    irep_idt identifier = binding_token.text;

    // note that the previous bindings are _not_ visible yet
    exprt value = expression();

    if(next_token() != smt2_tokenizert::CLOSE)
      throw error("expected ')' after value in binding");

    bindings.push_back(std::pair<irep_idt, exprt>(identifier, value));
  }

  if(next_token() != smt2_tokenizert::CLOSE)
    throw error("expected ')' at end of bindings");

  // we may hide identifiers in outer scopes
  std::vector<std::pair<irep_idt, idt>> saved_ids;

  // add the bindings to the id_map
  for(auto &b : bindings)
  {
    auto insert_result = id_map.insert({b.first, idt{idt::BINDING, b.second}});
    if(!insert_result.second) // already there
    {
      auto &id_entry = *insert_result.first;
      saved_ids.emplace_back(id_entry.first, std::move(id_entry.second));
      id_entry.second = idt{idt::BINDING, b.second};
    }
  }

  // now parse, with bindings in place
  exprt where = expression();

  if(next_token() != smt2_tokenizert::CLOSE)
    throw error("expected ')' after let");

  binding_exprt::variablest variables;
  exprt::operandst values;

  for(const auto &b : bindings)
  {
    variables.push_back(symbol_exprt(b.first, b.second.type()));
    values.push_back(b.second);
  }

  // delete the bindings from the id_map
  for(const auto &binding : bindings)
    id_map.erase(binding.first);

  // restore any previous ids
  for(auto &saved_id : saved_ids)
    id_map.insert(std::move(saved_id));

  return let_exprt(variables, values, where);
}

std::pair<binding_exprt::variablest, exprt> smt2_parsert::binding(irep_idt id)
{
  if(next_token() != smt2_tokenizert::OPEN)
    throw error() << "expected bindings after " << id;

  binding_exprt::variablest bindings;

  while(smt2_tokenizer.peek() == smt2_tokenizert::OPEN)
  {
    next_token();

    auto binding_token = next_token();
    if(binding_token != smt2_tokenizert::SYMBOL)
      throw error("expected symbol in binding");

    irep_idt identifier = binding_token.text;

    typet type = sort();

    if(next_token() != smt2_tokenizert::CLOSE)
      throw error("expected ')' after sort in binding");

    bindings.push_back(symbol_exprt(identifier, type));
  }

  if(next_token() != smt2_tokenizert::CLOSE)
    throw error("expected ')' at end of bindings");

  // we may hide identifiers in outer scopes
  std::vector<std::pair<irep_idt, idt>> saved_ids;

  // add the bindings to the id_map
  for(auto &b : bindings)
  {
    auto insert_result =
      id_map.insert({b.identifier(), idt{idt::BINDING, b.type()}});
    if(!insert_result.second) // already there
    {
      auto &id_entry = *insert_result.first;
      saved_ids.emplace_back(id_entry.first, std::move(id_entry.second));
      id_entry.second = idt{idt::BINDING, b.type()};
    }
  }

  // now parse, with bindings in place
  exprt expr = expression();

  if(next_token() != smt2_tokenizert::CLOSE)
    throw error() << "expected ')' after " << id;

  // remove bindings from id_map
  for(const auto &b : bindings)
    id_map.erase(b.identifier());

  // restore any previous ids
  for(auto &saved_id : saved_ids)
    id_map.insert(std::move(saved_id));

  return {std::move(bindings), std::move(expr)};
}

exprt smt2_parsert::lambda_expression()
{
  auto binding = this->binding(ID_lambda);
  return lambda_exprt(binding.first, binding.second);
}

exprt smt2_parsert::quantifier_expression(irep_idt id)
{
  auto binding = this->binding(id);

  if(!binding.second.is_boolean())
    throw error() << id << " expects a boolean term";

  return quantifier_exprt(id, binding.first, binding.second);
}

exprt smt2_parsert::function_application(
  const symbol_exprt &function,
  const exprt::operandst &op)
{
  const auto &function_type = to_mathematical_function_type(function.type());

  // check the arguments
  if(op.size() != function_type.domain().size())
    throw error("wrong number of arguments for function");

  for(std::size_t i = 0; i < op.size(); i++)
  {
    if(op[i].type() != function_type.domain()[i])
      throw error("wrong type for arguments for function");
  }

  return function_application_exprt(function, op);
}

exprt smt2_parsert::cast_bv_to_signed(const exprt &expr)
{
  if(expr.type().id() == ID_signedbv) // no need to cast
    return expr;

  if(expr.type().id() != ID_unsignedbv)
    throw error("expected unsigned bitvector");

  const auto width = to_unsignedbv_type(expr.type()).get_width();
  return typecast_exprt(expr, signedbv_typet(width));
}

exprt::operandst smt2_parsert::cast_bv_to_signed(const exprt::operandst &op)
{
  exprt::operandst result;
  result.reserve(op.size());

  for(const auto &expr : op)
    result.push_back(cast_bv_to_signed(expr));

  return result;
}

exprt smt2_parsert::cast_bv_to_unsigned(const exprt &expr)
{
  if(expr.type().id() == ID_unsignedbv) // no need to cast
    return expr;

  if(expr.type().id() != ID_signedbv)
    throw error("expected signed bitvector");

  const auto width = to_signedbv_type(expr.type()).get_width();
  return typecast_exprt(expr, unsignedbv_typet(width));
}

void smt2_parsert::check_matching_operand_types(
  const exprt::operandst &op) const
{
  for(std::size_t i = 1; i < op.size(); i++)
  {
    if(op[i].type() != op[0].type())
    {
      throw error() << "expression must have operands with matching types,"
                       " but got '"
                    << smt2_format(op[0].type()) << "' and '"
                    << smt2_format(op[i].type()) << '\'';
    }
  }
}

exprt smt2_parsert::multi_ary(irep_idt id, const exprt::operandst &op)
{
  if(op.empty())
    throw error("expression must have at least one operand");

  check_matching_operand_types(op);

  exprt result(id, op[0].type());
  result.operands() = op;
  return result;
}

exprt smt2_parsert::binary_predicate(irep_idt id, const exprt::operandst &op)
{
  if(op.size() != 2)
    throw error("expression must have two operands");

  check_matching_operand_types(op);

  return binary_predicate_exprt(op[0], id, op[1]);
}

exprt smt2_parsert::unary(irep_idt id, const exprt::operandst &op)
{
  if(op.size() != 1)
    throw error("expression must have one operand");

  return unary_exprt(id, op[0], op[0].type());
}

exprt smt2_parsert::binary(irep_idt id, const exprt::operandst &op)
{
  if(op.size() != 2)
    throw error("expression must have two operands");

  check_matching_operand_types(op);

  return binary_exprt(op[0], id, op[1], op[0].type());
}

exprt smt2_parsert::function_application_ieee_float_eq(
  const exprt::operandst &op)
{
  if(op.size() != 2)
    throw error() << "FloatingPoint equality takes two operands";

  if(op[0].type().id() != ID_floatbv || op[1].type().id() != ID_floatbv)
    throw error() << "FloatingPoint equality takes FloatingPoint operands";

  if(op[0].type() != op[1].type())
  {
    throw error() << "FloatingPoint equality takes FloatingPoint operands with "
                  << "matching sort, but got " << smt2_format(op[0].type())
                  << " vs " << smt2_format(op[1].type());
  }

  return ieee_float_equal_exprt(op[0], op[1]);
}

exprt smt2_parsert::function_application_ieee_float_op(
  const irep_idt &id,
  const exprt::operandst &op)
{
  if(op.size() != 3)
    throw error() << id << " takes three operands";

  if(op[1].type().id() != ID_floatbv || op[2].type().id() != ID_floatbv)
    throw error() << id << " takes FloatingPoint operands";

  if(op[1].type() != op[2].type())
  {
    throw error() << id << " takes FloatingPoint operands with matching sort, "
                  << "but got " << smt2_format(op[1].type()) << " vs "
                  << smt2_format(op[2].type());
  }

  // clang-format off
  const irep_idt expr_id =
    id == "fp.add" ? ID_floatbv_plus :
    id == "fp.sub" ? ID_floatbv_minus :
    id == "fp.mul" ? ID_floatbv_mult :
    id == "fp.div" ? ID_floatbv_div :
    throw error("unsupported floating-point operation");
  // clang-format on

  return ieee_float_op_exprt(op[1], expr_id, op[2], op[0]);
}

exprt smt2_parsert::function_application_fp(const exprt::operandst &op)
{
  // floating-point from bit-vectors
  if(op.size() != 3)
    throw error("fp takes three operands");

  if(op[0].type().id() != ID_unsignedbv)
    throw error("fp takes BitVec as first operand");

  if(op[1].type().id() != ID_unsignedbv)
    throw error("fp takes BitVec as second operand");

  if(op[2].type().id() != ID_unsignedbv)
    throw error("fp takes BitVec as third operand");

  if(to_unsignedbv_type(op[0].type()).get_width() != 1)
    throw error("fp takes BitVec of size 1 as first operand");

  const auto width_e = to_unsignedbv_type(op[1].type()).get_width();
  const auto width_f = to_unsignedbv_type(op[2].type()).get_width();

  // stitch the bits together
  const auto concat_type = unsignedbv_typet(width_f + width_e + 1);

  // We need a bitvector type without numerical interpretation
  // to do this conversion.
  const auto bv_type = bv_typet(concat_type.get_width());

  // The target type
  const auto fp_type = ieee_float_spect(width_f, width_e).to_type();

  return typecast_exprt(
    typecast_exprt(
      concatenation_exprt(exprt::operandst(op), concat_type), bv_type),
    fp_type);
}

exprt smt2_parsert::function_application_with_id(const irep_idt &id)
{
  if(id == "_") // indexed identifier
  {
    // indexed identifier
    auto id_token = next_token();
    if(id_token != smt2_tokenizert::SYMBOL)
      throw error("expected symbol after '_'");

    const auto inner_id = id_token.text;

    if(has_prefix(inner_id, "bv"))
    {
      mp_integer i =
        string2integer(std::string(inner_id, 2, std::string::npos));

      auto width_token = next_token();
      if(width_token != smt2_tokenizert::NUMERAL)
        throw error("expected numeral as bitvector literal width");

      auto width = std::stoll(width_token.text);

      if(next_token() != smt2_tokenizert::CLOSE)
        throw error("expected ')' after bitvector literal");

      return from_integer(i, unsignedbv_typet(width));
    }
    else if(inner_id == "+oo" || inner_id == "-oo" || inner_id == "NaN")
    {
      // These are the "plus infinity", "minus infinity" and NaN
      // floating-point literals.
      auto e_token = next_token();
      if(e_token != smt2_tokenizert::NUMERAL)
        throw error() << "expected number after " << inner_id;

      auto width_e = std::stoll(e_token.text);

      auto f_token = next_token();
      if(f_token != smt2_tokenizert::NUMERAL)
        throw error() << "expected second number after " << inner_id;

      auto width_f = std::stoll(f_token.text);

      if(next_token() != smt2_tokenizert::CLOSE)
        throw error() << "expected ')' after " << inner_id;

      // width_f *includes* the hidden bit
      const ieee_float_spect spec(width_f - 1, width_e);

      if(inner_id == "+oo")
        return ieee_floatt::plus_infinity(spec).to_expr();
      else if(inner_id == "-oo")
        return ieee_floatt::minus_infinity(spec).to_expr();
      else // NaN
        return ieee_floatt::NaN(spec).to_expr();
    }
    else
    {
      throw error() << "unknown indexed identifier " << inner_id;
    }
  }
  else if(id == "!")
  {
    // these are "term attributes"
    const auto term = expression();

    while(smt2_tokenizer.peek() == smt2_tokenizert::KEYWORD)
    {
      auto kw_token = next_token(); // eat the keyword
      if(kw_token.text == "named")
      {
        // 'named terms' must be Boolean
        if(!term.is_boolean())
          throw error("named terms must be Boolean");

        auto name_token = next_token();
        if(name_token == smt2_tokenizert::SYMBOL)
        {
          const symbol_exprt symbol_expr(name_token.text, bool_typet());
          named_terms.emplace(
            symbol_expr.identifier(), named_termt(term, symbol_expr));
        }
        else
          throw error("invalid name attribute, expected symbol");
      }
      else
        throw error("unknown term attribute");
    }

    if(next_token() != smt2_tokenizert::CLOSE)
      throw error("expected ')' at end of term attribute");
    else
      return term;
  }
  else
  {
    // non-indexed symbol, look up in expression table
    const auto e_it = expressions.find(id2string(id));
    if(e_it != expressions.end())
      return e_it->second();

    // get the operands
    auto op = operands();

    // rummage through id_map
    auto id_it = id_map.find(id);
    if(id_it != id_map.end())
    {
      if(id_it->second.type.id() == ID_mathematical_function)
      {
        return function_application(symbol_exprt(id, id_it->second.type), op);
      }
      else
        return symbol_exprt(id, id_it->second.type);
    }
    else
      throw error() << "unknown function symbol '" << id << '\'';
  }

  UNREACHABLE;
}

exprt smt2_parsert::function_application()
{
  auto token = next_token();

  switch(token)
  {
  case smt2_tokenizert::SYMBOL:
    return function_application_with_id(token.text);

  case smt2_tokenizert::OPEN: // likely indexed identifier
    if(smt2_tokenizer.peek() == smt2_tokenizert::SYMBOL)
    {
      auto sym_token = next_token(); // eat symbol
      if(sym_token.text == "_")
      {
        // indexed identifier
        auto id_token = next_token();
        if(id_token != smt2_tokenizert::SYMBOL)
          throw error("expected symbol after '_'");

        irep_idt id = id_token.text; // hash it

        if(id == "extract")
        {
          auto upper_token = next_token();
          if(upper_token != smt2_tokenizert::NUMERAL)
            throw error("expected numeral after extract");

          auto upper = std::stoll(upper_token.text);

          auto lower_token = next_token();
          if(lower_token != smt2_tokenizert::NUMERAL)
            throw error("expected two numerals after extract");

          auto lower = std::stoll(lower_token.text);

          if(next_token() != smt2_tokenizert::CLOSE)
            throw error("expected ')' after extract");

          auto op = operands();

          if(op.size() != 1)
            throw error("extract takes one operand");

          if(upper < lower)
            throw error("extract got bad indices");

          auto lower_e = from_integer(lower, integer_typet());

          unsignedbv_typet t(upper - lower + 1);

          return extractbits_exprt(op[0], lower_e, t);
        }
        else if(
          id == "rotate_left" || id == "rotate_right" || id == ID_repeat ||
          id == "sign_extend" || id == "zero_extend")
        {
          auto index_token = next_token();
          if(index_token != smt2_tokenizert::NUMERAL)
            throw error() << "expected numeral after " << id;

          auto index = string2integer(index_token.text);

          if(next_token() != smt2_tokenizert::CLOSE)
            throw error() << "expected ')' after " << id << " index";

          auto op = operands();

          if(op.size() != 1)
            throw error() << id << " takes one operand";

          if(id == "rotate_left")
          {
            auto dist = from_integer(index, integer_typet());
            return binary_exprt(op[0], ID_rol, dist, op[0].type());
          }
          else if(id == "rotate_right")
          {
            auto dist = from_integer(index, integer_typet());
            return binary_exprt(op[0], ID_ror, dist, op[0].type());
          }
          else if(id == "sign_extend")
          {
            // we first convert to a signed type of the original width,
            // then extend to the new width, and then go to unsigned
            const auto width = to_unsignedbv_type(op[0].type()).get_width();
            const signedbv_typet small_signed_type{width};
            const signedbv_typet large_signed_type{width + index};
            const unsignedbv_typet unsigned_type{width + index};

            return typecast_exprt(
              typecast_exprt(
                typecast_exprt(op[0], small_signed_type), large_signed_type),
              unsigned_type);
          }
          else if(id == ID_zero_extend)
          {
            auto width = to_unsignedbv_type(op[0].type()).get_width();
            unsignedbv_typet unsigned_type{width + index};

            return zero_extend_exprt{op[0], unsigned_type};
          }
          else if(id == ID_repeat)
          {
            auto i = from_integer(index, integer_typet());
            auto width = to_unsignedbv_type(op[0].type()).get_width() * index;
            return replication_exprt(i, op[0], unsignedbv_typet(width));
          }
          else
            return nil_exprt();
        }
        else if(id == "to_fp")
        {
          auto e_token = next_token();
          if(e_token != smt2_tokenizert::NUMERAL)
            throw error("expected number after to_fp");

          auto width_e = std::stoll(e_token.text);

          auto f_token = next_token();
          if(f_token != smt2_tokenizert::NUMERAL)
            throw error("expected second number after to_fp");

          auto width_f = std::stoll(f_token.text);

          if(next_token() != smt2_tokenizert::CLOSE)
            throw error("expected ')' after to_fp");

          // width_f *includes* the hidden bit
          const ieee_float_spect spec(width_f - 1, width_e);

          auto first_operand = expression();

          // The SMT-LIB FloatingPoint theory gives `to_fp` several
          // overloads.  All but one take a rounding mode followed by a
          // source operand; the exception is the bit-pattern
          // reinterpretation
          //   ((_ to_fp eb sb) (_ BitVec eb+sb))
          // which takes a single bit-vector operand and no rounding mode,
          // interpreting those bits directly as the IEEE-754 interchange
          // encoding.  If the form closes after the first operand, this
          // is what we just parsed; otherwise the first operand was the
          // rounding mode (bound below) and a source operand follows.
          if(smt2_tokenizer.peek() == smt2_tokenizert::CLOSE)
          {
            next_token(); // eat the ')'

            if(
              first_operand.type().id() != ID_unsignedbv ||
              to_unsignedbv_type(first_operand.type()).get_width() !=
                spec.width())
            {
              throw error() << "to_fp bit-pattern reinterpretation expects a "
                               "bit-vector operand of width "
                            << spec.width();
            }

            // Reinterpret the bits as a float.  Routing through a generic
            // bit-vector type makes the conversion a bit-level reinterpret
            // (see boolbv_typecastt) rather than a numeric integer-to-float
            // conversion.
            return typecast_exprt{
              typecast_exprt{std::move(first_operand), bv_typet{spec.width()}},
              spec.to_type()};
          }

          // The genuine rounding-mode + source-operand path.
          const exprt &rounding_mode = first_operand;

          auto source_op = expression();

          if(next_token() != smt2_tokenizert::CLOSE)
            throw error("expected ')' at the end of to_fp");

          // There are several options for the source operand:
          // 1) real or integer
          // 2) bit-vector, which is interpreted as signed 2's complement
          // 3) another floating-point format
          if(
            source_op.type().id() == ID_real ||
            source_op.type().id() == ID_integer)
          {
            // For now, we can only do this when
            // the source operand is a constant.
            if(source_op.is_constant())
            {
              mp_integer significand, exponent;

              const auto &real_number =
                id2string(to_constant_expr(source_op).get_value());
              auto dot_pos = real_number.find('.');
              if(dot_pos == std::string::npos)
              {
                exponent = 0;
                significand = string2integer(real_number);
              }
              else
              {
                // remove the '.'
                std::string significand_str;
                significand_str.reserve(real_number.size());
                for(auto ch : real_number)
                {
                  if(ch != '.')
                    significand_str += ch;
                }

                exponent =
                  mp_integer(dot_pos) - mp_integer(real_number.size()) + 1;
                significand = string2integer(significand_str);
              }

              ieee_floatt a(
                spec,
                static_cast<ieee_floatt::rounding_modet>(
                  numeric_cast_v<int>(to_constant_expr(rounding_mode))));
              a.from_base10(significand, exponent);
              return a.to_expr();
            }
            else
              throw error()
                << "to_fp for non-constant real expressions is not implemented";
          }
          else if(source_op.type().id() == ID_unsignedbv)
          {
            // The operand is hard-wired to be interpreted as a signed number.
            return floatbv_typecast_exprt(
              typecast_exprt(
                source_op,
                signedbv_typet(
                  to_unsignedbv_type(source_op.type()).get_width())),
              rounding_mode,
              spec.to_type());
          }
          else if(source_op.type().id() == ID_floatbv)
          {
            return floatbv_typecast_exprt(
              source_op, rounding_mode, spec.to_type());
          }
          else
            throw error() << "unexpected sort given as operand to to_fp";
        }
        else if(id == "to_fp_unsigned")
        {
          auto e_token = next_token();
          if(e_token != smt2_tokenizert::NUMERAL)
            throw error("expected number after to_fp_unsigned");

          auto width_e = std::stoll(e_token.text);

          auto f_token = next_token();
          if(f_token != smt2_tokenizert::NUMERAL)
            throw error("expected second number after to_fp_unsigned");

          auto width_f = std::stoll(f_token.text);

          if(next_token() != smt2_tokenizert::CLOSE)
            throw error("expected ')' after to_fp_unsigned");

          // width_f *includes* the hidden bit
          const ieee_float_spect spec(width_f - 1, width_e);

          auto rounding_mode = expression();

          auto source_op = expression();

          if(next_token() != smt2_tokenizert::CLOSE)
            throw error("expected ')' at the end of to_fp_unsigned");

          if(source_op.type().id() == ID_unsignedbv)
          {
            // The operand is hard-wired to be interpreted
            // as an unsigned number.
            return floatbv_typecast_exprt(
              source_op, rounding_mode, spec.to_type());
          }
          else
            throw error()
              << "unexpected sort given as operand to to_fp_unsigned";
        }
        else if(id == "fp.to_sbv" || id == "fp.to_ubv")
        {
          // These are indexed by the number of bits of the result.
          auto width_token = next_token();
          if(width_token != smt2_tokenizert::NUMERAL)
            throw error() << "expected number after " << id;

          auto width = std::stoll(width_token.text);

          if(next_token() != smt2_tokenizert::CLOSE)
            throw error() << "expected ')' after " << id;

          auto op = operands();

          if(op.size() != 2)
            throw error() << id << " takes two operands";

          if(op[1].type().id() != ID_floatbv)
            throw error() << id << " takes a FloatingPoint operand";

          if(id == "fp.to_sbv")
            return typecast_exprt(
              floatbv_typecast_exprt(op[1], op[0], signedbv_typet(width)),
              unsignedbv_typet(width));
          else
            return floatbv_typecast_exprt(
              op[1], op[0], unsignedbv_typet(width));
        }
        else
        {
          throw error() << "unknown indexed identifier '" << id << '\'';
        }
      }
      else if(sym_token.text == "as")
      {
        // This is an extension understood by Z3 and CVC4.
        if(
          smt2_tokenizer.peek() == smt2_tokenizert::SYMBOL &&
          smt2_tokenizer.peek().text == "const")
        {
          next_token(); // eat the "const"
          auto sort = this->sort();

          if(sort.id() != ID_array)
          {
            throw error()
              << "unexpected 'as const' expression expects array type";
          }

          const auto &array_sort = to_array_type(sort);

          if(next_token() != smt2_tokenizert::CLOSE)
            throw error() << "expecting ')' after sort in 'as const'";

          auto value = expression();

          if(value.type() != array_sort.element_type())
            throw error() << "unexpected 'as const' with wrong element type";

          if(next_token() != smt2_tokenizert::CLOSE)
            throw error() << "expecting ')' at the end of 'as const'";

          return array_of_exprt(value, array_sort);
        }
        else
          throw error() << "unexpected 'as' expression";
      }
      else
      {
        // just double parentheses
        exprt tmp = expression();

        if(
          next_token() != smt2_tokenizert::CLOSE &&
          next_token() != smt2_tokenizert::CLOSE)
        {
          throw error("mismatched parentheses in an expression");
        }

        return tmp;
      }
    }
    else
    {
      // just double parentheses
      exprt tmp = expression();

      if(
        next_token() != smt2_tokenizert::CLOSE &&
        next_token() != smt2_tokenizert::CLOSE)
      {
        throw error("mismatched parentheses in an expression");
      }

      return tmp;
    }
    break;

  case smt2_tokenizert::CLOSE:
  case smt2_tokenizert::NUMERAL:
  case smt2_tokenizert::STRING_LITERAL:
  case smt2_tokenizert::END_OF_FILE:
  case smt2_tokenizert::NONE:
  case smt2_tokenizert::KEYWORD:
    // just parentheses
    exprt tmp = expression();
    if(next_token() != smt2_tokenizert::CLOSE)
      throw error("mismatched parentheses in an expression");

    return tmp;
  }

  UNREACHABLE;
}

exprt smt2_parsert::bv_division(
  const exprt::operandst &operands,
  bool is_signed)
{
  if(operands.size() != 2)
    throw error() << "bitvector division expects two operands";

  // SMT-LIB2 defines the result of division by 0 to be 1....1
  auto divisor = symbol_exprt("divisor", operands[1].type());
  auto divisor_is_zero = equal_exprt(divisor, from_integer(0, divisor.type()));
  auto all_ones = to_unsignedbv_type(operands[0].type()).largest_expr();

  exprt division_result;

  if(is_signed)
  {
    auto signed_operands = cast_bv_to_signed({operands[0], divisor});
    division_result =
      cast_bv_to_unsigned(div_exprt(signed_operands[0], signed_operands[1]));
  }
  else
    division_result = div_exprt(operands[0], divisor);

  return let_exprt(
    {divisor},
    operands[1],
    if_exprt(divisor_is_zero, all_ones, division_result));
}

exprt smt2_parsert::bv_mod(
  const exprt::operandst &operands,
  bool is_signed,
  bool sign_of_divisor)
{
  if(operands.size() != 2)
    throw error() << "bitvector modulo expects two operands";

  // SMT-LIB2 defines the result of "lhs modulo 0" to be "lhs"
  auto dividend = symbol_exprt("dividend", operands[0].type());
  auto divisor = symbol_exprt("divisor", operands[1].type());
  auto divisor_is_zero = equal_exprt(divisor, from_integer(0, divisor.type()));

  exprt mod_result;

  // bvurem and bvsrem match our mod_exprt, whose result has the sign
  // of the dividend; bvsmod matches floor_mod_exprt, whose result has
  // the sign of the divisor.
  if(is_signed)
  {
    auto signed_operands = cast_bv_to_signed({dividend, divisor});
    if(sign_of_divisor)
      mod_result = cast_bv_to_unsigned(
        floor_mod_exprt(signed_operands[0], signed_operands[1]));
    else
      mod_result =
        cast_bv_to_unsigned(mod_exprt(signed_operands[0], signed_operands[1]));
  }
  else
    mod_result = mod_exprt(dividend, divisor);

  return let_exprt(
    {dividend, divisor},
    {operands[0], operands[1]},
    if_exprt(divisor_is_zero, dividend, mod_result));
}

exprt smt2_parsert::expression()
{
  // Deeply nested (let ((x v)) (let ((y w)) ...)) expressions -- common in
  // SMT-COMP benchmarks -- would otherwise descend recursively once per
  // nested let and overflow the call stack. Collect such nested lets on an
  // explicit frame stack first, then parse the innermost non-let body, and
  // finally walk the frame stack back out to build the let_exprt chain.
  struct let_framet
  {
    std::vector<std::pair<irep_idt, exprt>> bindings;
    std::vector<std::pair<irep_idt, idt>> saved_ids;
  };
  std::vector<let_framet> let_stack;

  auto apply_let_frames = [&](exprt body) -> exprt
  {
    for(auto it = let_stack.rbegin(); it != let_stack.rend(); ++it)
    {
      if(next_token() != smt2_tokenizert::CLOSE)
        throw error("expected ')' after let");

      binding_exprt::variablest variables;
      exprt::operandst values;
      variables.reserve(it->bindings.size());
      values.reserve(it->bindings.size());
      for(const auto &b : it->bindings)
      {
        variables.emplace_back(b.first, b.second.type());
        values.push_back(b.second);
      }

      // delete the bindings from the id_map, restoring any hidden ones
      for(const auto &b : it->bindings)
        id_map.erase(b.first);
      for(auto &saved : it->saved_ids)
        id_map.insert(std::move(saved));

      body =
        let_exprt(std::move(variables), std::move(values), std::move(body));
    }
    return body;
  };

  // Parse a leaf (atom): a symbol (expression-table constant or a bound/
  // declared identifier) or a numeral. Compound terms are handled elsewhere.
  auto parse_leaf = [this](const smt2_tokenizert::tokent &token) -> exprt
  {
    switch(token)
    {
    case smt2_tokenizert::SYMBOL:
    {
      const auto &identifier = token.text;

      // in the expression table?
      const auto e_it = expressions.find(identifier);
      if(e_it != expressions.end())
        return e_it->second();

      // rummage through id_map
      auto id_it = id_map.find(identifier);
      if(id_it != id_map.end())
      {
        symbol_exprt symbol_expr(identifier, id_it->second.type);
        if(token.quoted_symbol)
          symbol_expr.set(ID_C_quoted, true);
        return std::move(symbol_expr);
      }

      // don't know, give up
      throw error() << "unknown expression '" << identifier << '\'';
    }

    case smt2_tokenizert::NUMERAL:
    {
      const std::string &buffer = token.text;
      if(buffer.size() >= 2 && buffer[0] == '#' && buffer[1] == 'x')
      {
        mp_integer value =
          string2integer(std::string(buffer, 2, std::string::npos), 16);
        const std::size_t width = 4 * (buffer.size() - 2);
        CHECK_RETURN(width != 0 && width % 4 == 0);
        unsignedbv_typet type(width);
        return from_integer(value, type);
      }
      else if(buffer.size() >= 2 && buffer[0] == '#' && buffer[1] == 'b')
      {
        mp_integer value =
          string2integer(std::string(buffer, 2, std::string::npos), 2);
        const std::size_t width = buffer.size() - 2;
        CHECK_RETURN(width != 0);
        unsignedbv_typet type(width);
        return from_integer(value, type);
      }
      else
      {
        return constant_exprt(buffer, integer_typet());
      }
    }

    case smt2_tokenizert::END_OF_FILE:
      throw error("EOF in an expression");

    case smt2_tokenizert::OPEN:
    case smt2_tokenizert::CLOSE:
    case smt2_tokenizert::STRING_LITERAL:
    case smt2_tokenizert::NONE:
    case smt2_tokenizert::KEYWORD:
      throw error("unexpected token in an expression");
    }

    UNREACHABLE;
  };

  // A head symbol is a "simple" operand operator iff dispatching it via
  // function_application_with_id() consumes exactly the operand list (and no
  // further tokens). All expression-table operators and user-defined function
  // applications qualify; the listed heads do not, as they read additional
  // structure (bindings, sorts, indices) and are handled recursively -- which
  // is fine as they do not form the deeply-nested chains we must linearise.
  auto is_simple_op = [](const irep_idt &id)
  {
    return id != "let" && id != "lambda" && id != "exists" && id != "forall" &&
           id != "_" && id != "!";
  };

  // Dispatch an application whose head and operands are both already known,
  // reusing the expressions[]/id_map logic via precollected_operands.
  auto dispatch_app = [this](irep_idt head, exprt::operandst ops) -> exprt
  {
    precollected_operands = std::move(ops);
    exprt result = function_application_with_id(head);
    // A handler that left the operand list unconsumed is a nullary constant
    // (e.g. 'true') applied as if it were a function. Reject it rather than
    // silently discarding the operands, matching the recursive parser, which
    // did not accept such malformed applications.
    if(precollected_operands.has_value())
    {
      precollected_operands.reset();
      throw error() << "'" << head << "' is not a function";
    }
    return result;
  };

  // Parse the application whose opening '(' and simple head \p head0 have
  // already been consumed, collecting (possibly nested) operands on an
  // explicit stack rather than recursing once per nesting level. This is what
  // keeps a chain like (bvand x (bvand x (bvand x ...))) off the call stack.
  auto parse_application = [&](irep_idt head0) -> exprt
  {
    struct app_framet
    {
      irep_idt head;
      exprt::operandst operands;
    };
    std::vector<app_framet> app_stack;
    app_stack.push_back({std::move(head0), {}});

    // Attach a completed sub-term to the top frame, then collapse every frame
    // whose closing ')' immediately follows. Returns the final value once the
    // stack is exhausted, otherwise nullopt (the caller parses the next
    // operand of the new top frame).
    auto attach = [&](exprt val) -> std::optional<exprt>
    {
      while(true)
      {
        app_stack.back().operands.push_back(std::move(val));
        if(smt2_tokenizer.peek() == smt2_tokenizert::CLOSE)
        {
          next_token(); // eat ')'
          val = dispatch_app(
            app_stack.back().head, std::move(app_stack.back().operands));
          app_stack.pop_back();
          if(app_stack.empty())
            return val;
        }
        else
          return std::nullopt;
      }
    };

    while(true)
    {
      // top frame already complete (e.g. a nullary application)?
      if(smt2_tokenizer.peek() == smt2_tokenizert::CLOSE)
      {
        next_token(); // eat ')'
        exprt val = dispatch_app(
          app_stack.back().head, std::move(app_stack.back().operands));
        app_stack.pop_back();
        if(app_stack.empty())
          return val;
        if(auto final_value = attach(std::move(val)))
          return *final_value;
        continue;
      }

      // parse the next operand of the top frame
      if(smt2_tokenizer.peek() == smt2_tokenizert::OPEN)
      {
        next_token(); // consume '('

        if(smt2_tokenizer.peek() != smt2_tokenizert::SYMBOL)
        {
          // ((_ ...) ...) and similar -- shallow, recurse
          if(auto final_value = attach(function_application()))
            return *final_value;
          continue;
        }

        irep_idt op_id = next_token().text;
        if(is_simple_op(op_id))
        {
          app_stack.push_back({std::move(op_id), {}});
          continue; // start collecting this operand's own operands
        }

        // let / quantifier / lambda / indexed identifier / attribute operand
        if(auto final_value = attach(function_application_with_id(op_id)))
          return *final_value;
        continue;
      }

      // leaf operand
      if(auto final_value = attach(parse_leaf(next_token())))
        return *final_value;
    }
  };

  while(smt2_tokenizer.peek() == smt2_tokenizert::OPEN)
  {
    next_token(); // consume '('

    if(smt2_tokenizer.peek() != smt2_tokenizert::SYMBOL)
    {
      // '(' not followed by SYMBOL -- this is a nested function application
      // such as ((_ extract 3 0) op). function_application() consumes the
      // head token and dispatches; it expects the outer '(' to already be
      // consumed, which matches our state here.
      return apply_let_frames(function_application());
    }

    const irep_idt id = next_token().text; // consume the head SYMBOL

    if(id != "let")
    {
      // Not a let -- dispatch using the already-consumed head symbol. Simple
      // operand operators are collected iteratively (no per-level recursion);
      // the few heads that read extra structure are handled recursively.
      if(is_simple_op(id))
        return apply_let_frames(parse_application(id));
      else
        return apply_let_frames(function_application_with_id(id));
    }

    // It is a let -- parse the bindings and push a frame.
    let_framet frame;

    if(next_token() != smt2_tokenizert::OPEN)
      throw error("expected bindings after let");

    while(smt2_tokenizer.peek() == smt2_tokenizert::OPEN)
    {
      next_token(); // consume '('

      auto binding_token = next_token();
      if(binding_token != smt2_tokenizert::SYMBOL)
        throw error("expected symbol in binding");

      irep_idt binding_identifier = binding_token.text;

      // note that the previous bindings are _not_ visible yet
      exprt value = expression();

      if(next_token() != smt2_tokenizert::CLOSE)
        throw error("expected ')' after value in binding");

      frame.bindings.emplace_back(binding_identifier, std::move(value));
    }

    if(next_token() != smt2_tokenizert::CLOSE)
      throw error("expected ')' at end of bindings");

    // add the bindings to the id_map, so they are visible for the body;
    // we may hide identifiers in outer scopes
    for(const auto &b : frame.bindings)
    {
      auto insert_result =
        id_map.insert({b.first, idt{idt::BINDING, b.second}});
      if(!insert_result.second) // already there
      {
        auto &id_entry = *insert_result.first;
        frame.saved_ids.emplace_back(
          id_entry.first, std::move(id_entry.second));
        id_entry.second = idt{idt::BINDING, b.second};
      }
    }

    let_stack.push_back(std::move(frame));
    // loop back: the body of this let may itself be a let
  }

  // The next token is not '(' -- parse an atom.
  return apply_let_frames(parse_leaf(next_token()));
}

void smt2_parsert::setup_expressions()
{
  expressions["true"] = [] { return true_exprt(); };
  expressions["false"] = [] { return false_exprt(); };

  expressions["roundNearestTiesToEven"] = []
  {
    // we encode as 32-bit unsignedbv
    return from_integer(ieee_floatt::ROUND_TO_EVEN, unsignedbv_typet(32));
  };

  expressions["RNE"] = []
  {
    // we encode as 32-bit unsignedbv
    return from_integer(ieee_floatt::ROUND_TO_EVEN, unsignedbv_typet(32));
  };

  expressions["roundNearestTiesToAway"] = []
  {
    // we encode as 32-bit unsignedbv
    return from_integer(ieee_floatt::ROUND_TO_AWAY, unsignedbv_typet(32));
  };

  expressions["RNA"] = []
  {
    // we encode as 32-bit unsignedbv
    return from_integer(ieee_floatt::ROUND_TO_AWAY, unsignedbv_typet(32));
  };

  expressions["roundTowardPositive"] = []
  {
    // we encode as 32-bit unsignedbv
    return from_integer(ieee_floatt::ROUND_TO_PLUS_INF, unsignedbv_typet(32));
  };

  expressions["RTP"] = []
  {
    // we encode as 32-bit unsignedbv
    return from_integer(ieee_floatt::ROUND_TO_PLUS_INF, unsignedbv_typet(32));
  };

  expressions["roundTowardNegative"] = []
  {
    // we encode as 32-bit unsignedbv
    return from_integer(ieee_floatt::ROUND_TO_MINUS_INF, unsignedbv_typet(32));
  };

  expressions["RTN"] = []
  {
    // we encode as 32-bit unsignedbv
    return from_integer(ieee_floatt::ROUND_TO_MINUS_INF, unsignedbv_typet(32));
  };

  expressions["roundTowardZero"] = []
  {
    // we encode as 32-bit unsignedbv
    return from_integer(ieee_floatt::ROUND_TO_ZERO, unsignedbv_typet(32));
  };

  expressions["RTZ"] = []
  {
    // we encode as 32-bit unsignedbv
    return from_integer(ieee_floatt::ROUND_TO_ZERO, unsignedbv_typet(32));
  };

  expressions["lambda"] = [this] { return lambda_expression(); };
  expressions["let"] = [this] { return let_expression(); };
  expressions["exists"] = [this] { return quantifier_expression(ID_exists); };
  expressions["forall"] = [this] { return quantifier_expression(ID_forall); };
  expressions["and"] = [this] { return multi_ary(ID_and, operands()); };
  expressions["or"] = [this] { return multi_ary(ID_or, operands()); };
  expressions["xor"] = [this] { return multi_ary(ID_xor, operands()); };
  expressions["not"] = [this] { return unary(ID_not, operands()); };
  expressions["="] = [this] { return binary_predicate(ID_equal, operands()); };
  expressions["<="] = [this] { return binary_predicate(ID_le, operands()); };
  expressions[">="] = [this] { return binary_predicate(ID_ge, operands()); };
  expressions["<"] = [this] { return binary_predicate(ID_lt, operands()); };
  expressions[">"] = [this] { return binary_predicate(ID_gt, operands()); };

  expressions["bvule"] = [this] { return binary_predicate(ID_le, operands()); };

  expressions["bvsle"] = [this]
  { return binary_predicate(ID_le, cast_bv_to_signed(operands())); };

  expressions["bvuge"] = [this] { return binary_predicate(ID_ge, operands()); };

  expressions["bvsge"] = [this]
  { return binary_predicate(ID_ge, cast_bv_to_signed(operands())); };

  expressions["bvult"] = [this] { return binary_predicate(ID_lt, operands()); };

  expressions["bvslt"] = [this]
  { return binary_predicate(ID_lt, cast_bv_to_signed(operands())); };

  expressions["bvugt"] = [this] { return binary_predicate(ID_gt, operands()); };

  expressions["bvsgt"] = [this]
  { return binary_predicate(ID_gt, cast_bv_to_signed(operands())); };

  expressions["bvcomp"] = [this]
  {
    auto b0 = from_integer(0, unsignedbv_typet(1));
    auto b1 = from_integer(1, unsignedbv_typet(1));
    return if_exprt(binary_predicate(ID_equal, operands()), b1, b0);
  };

  expressions["bvashr"] = [this]
  {
    const auto op = operands();
    if(op.size() != 2)
      throw error("bvashr takes two operands");
    check_matching_operand_types(op);
    // The distance is an unsigned number: only the shifted operand is cast
    // to signed, as a negative distance has no meaning.
    return cast_bv_to_unsigned(ashr_exprt{cast_bv_to_signed(op[0]), op[1]});
  };

  expressions["bvlshr"] = [this] { return binary(ID_lshr, operands()); };
  expressions["bvshr"] = [this] { return binary(ID_lshr, operands()); };
  expressions["bvlshl"] = [this] { return binary(ID_shl, operands()); };
  expressions["bvashl"] = [this] { return binary(ID_shl, operands()); };
  expressions["bvshl"] = [this] { return binary(ID_shl, operands()); };
  expressions["bvand"] = [this] { return multi_ary(ID_bitand, operands()); };
  expressions["bvnand"] = [this] { return multi_ary(ID_bitnand, operands()); };
  expressions["bvor"] = [this] { return multi_ary(ID_bitor, operands()); };
  expressions["bvnor"] = [this] { return multi_ary(ID_bitnor, operands()); };
  expressions["bvxor"] = [this] { return multi_ary(ID_bitxor, operands()); };
  expressions["bvxnor"] = [this] { return multi_ary(ID_bitxnor, operands()); };
  expressions["bvnot"] = [this] { return unary(ID_bitnot, operands()); };
  expressions["bvneg"] = [this] { return unary(ID_unary_minus, operands()); };
  expressions["bvadd"] = [this] { return multi_ary(ID_plus, operands()); };
  expressions["+"] = [this] { return multi_ary(ID_plus, operands()); };
  expressions["bvsub"] = [this] { return binary(ID_minus, operands()); };
  expressions["bvmul"] = [this] { return multi_ary(ID_mult, operands()); };
  expressions["*"] = [this] { return multi_ary(ID_mult, operands()); };

  expressions["-"] = [this]
  {
    auto op = operands();
    if(op.size() == 1)
      return unary(ID_unary_minus, op);
    else
      return binary(ID_minus, op);
  };

  expressions["bvsdiv"] = [this] { return bv_division(operands(), true); };
  expressions["bvudiv"] = [this] { return bv_division(operands(), false); };
  expressions["/"] = [this] { return binary(ID_div, operands()); };
  expressions["div"] = [this] { return binary(ID_div, operands()); };

  expressions["bvsrem"] = [this] { return bv_mod(operands(), true, false); };
  expressions["bvurem"] = [this] { return bv_mod(operands(), false, false); };

  // 2's complement signed remainder (sign follows divisor)
  expressions["bvsmod"] = [this] { return bv_mod(operands(), true, true); };

  expressions["mod"] = [this]
  {
    // SMT-LIB2 uses Boute's Euclidean definition for mod,
    // which is never negative and undefined when the second
    // argument is zero.
    return binary(ID_euclidean_mod, operands());
  };

  expressions["concat"] = [this]
  {
    auto op = operands();

    // add the widths
    auto op_width = make_range(op).map(
      [](const exprt &o) { return to_bitvector_type(o.type()).get_width(); });

    const std::size_t total_width =
      std::accumulate(op_width.begin(), op_width.end(), 0);

    return concatenation_exprt(std::move(op), unsignedbv_typet(total_width));
  };

  expressions["distinct"] = [this]
  {
    // pair-wise different constraint, multi-ary
    auto op = operands();
    if(op.size() == 2)
      return binary_predicate(ID_notequal, op);
    else
    {
      std::vector<exprt> pairwise_constraints;
      for(std::size_t i = 0; i < op.size(); i++)
      {
        for(std::size_t j = i; j < op.size(); j++)
        {
          if(i != j)
            pairwise_constraints.push_back(
              binary_exprt(op[i], ID_notequal, op[j], bool_typet()));
        }
      }
      return multi_ary(ID_and, pairwise_constraints);
    }
  };

  expressions["ite"] = [this]
  {
    auto op = operands();

    if(op.size() != 3)
      throw error("ite takes three operands");

    if(!op[0].is_boolean())
      throw error("ite takes a boolean as first operand");

    if(op[1].type() != op[2].type())
      throw error("ite needs matching types");

    return if_exprt(op[0], op[1], op[2]);
  };

  expressions["implies"] = [this] { return binary(ID_implies, operands()); };

  expressions["=>"] = [this] { return binary(ID_implies, operands()); };

  expressions["select"] = [this]
  {
    auto op = operands();

    // array index
    if(op.size() != 2)
      throw error("select takes two operands");

    if(op[0].type().id() != ID_array)
      throw error("select expects array operand");

    return index_exprt(op[0], op[1]);
  };

  expressions["store"] = [this]
  {
    auto op = operands();

    // array update
    if(op.size() != 3)
      throw error("store takes three operands");

    if(op[0].type().id() != ID_array)
      throw error("store expects array operand");

    if(to_array_type(op[0].type()).element_type() != op[2].type())
      throw error("store expects value that matches array element type");

    return with_exprt(op[0], op[1], op[2]);
  };

  // Helper: parse and validate a single FloatingPoint operand.
  auto fp_unary_operand = [this](const std::string &name)
  {
    auto op = operands();

    if(op.size() != 1)
      throw error(name + " takes one operand");

    if(op[0].type().id() != ID_floatbv)
      throw error(name + " takes FloatingPoint operand");

    return std::move(op[0]);
  };

  expressions["fp.abs"] = [fp_unary_operand]
  { return abs_exprt{fp_unary_operand("fp.abs")}; };

  expressions["fp.isNaN"] = [fp_unary_operand]
  { return isnan_exprt{fp_unary_operand("fp.isNaN")}; };

  expressions["fp.isInfinite"] = [fp_unary_operand]
  { return isinf_exprt{fp_unary_operand("fp.isInfinite")}; };

  expressions["fp.isNormal"] = [fp_unary_operand]
  { return isnormal_exprt{fp_unary_operand("fp.isNormal")}; };

  expressions["fp.isZero"] = [fp_unary_operand]
  {
    return not_exprt{
      typecast_exprt{fp_unary_operand("fp.isZero"), bool_typet{}}};
  };

  expressions["fp.isSubnormal"] = [fp_unary_operand]
  {
    auto op = fp_unary_operand("fp.isSubnormal");

    // subnormal iff finite, non-zero, and not normal -- mirrors
    // SMT-LIB's own definition of fp.isSubnormal (Theory of
    // Floating-Point Numbers).
    //
    // Do *not* turn the third reference to `op` below into
    // `std::move(op)` to avoid the extra copy. Although C++17
    // [dcl.init.list]/4 mandates left-to-right evaluation of the
    // initializer-clauses of a braced-init-list, MSVC's
    // implementation has been unreliable for direct-list-init of a
    // constructor (observed under cl.exe on the windows-2022 and
    // windows-2025 GitHub Actions runners). With the move, the
    // last clause is sequenced before the earlier clauses read
    // `op`; the earlier clauses then see a moved-from `op` whose
    // `type()` is `nil`, which trips
    // `boolbv_widtht::get_entry(nil)` further down the conversion
    // pipeline. Three copies are correct, portable, and cheap
    // (irept uses sharing, so each copy is a refcount bump).
    return and_exprt{
      isfinite_exprt{op},
      typecast_exprt{op, bool_typet{}}, // != 0
      not_exprt{isnormal_exprt{op}}};
  };

  expressions["fp.isNegative"] = [fp_unary_operand]
  {
    auto op = fp_unary_operand("fp.isNegative");

    // negative iff sign bit is 1 and not NaN. The explicit
    // not(isnan) is required: float_bvt::sign_bit returns the raw
    // top bit of the bit-vector encoding (true for -NaN), whereas
    // SMT-LIB's fp.isNegative is false for any NaN. Do not drop the
    // NaN guard.
    return and_exprt{not_exprt{isnan_exprt{op}}, sign_exprt{op}};
  };

  expressions["fp.isPositive"] = [fp_unary_operand]
  {
    auto op = fp_unary_operand("fp.isPositive");

    // positive iff sign bit is 0 and not NaN
    return and_exprt{not_exprt{isnan_exprt{op}}, not_exprt{sign_exprt{op}}};
  };

  expressions["fp"] = [this] { return function_application_fp(operands()); };

  expressions["fp.add"] = [this]
  { return function_application_ieee_float_op("fp.add", operands()); };

  expressions["fp.mul"] = [this]
  { return function_application_ieee_float_op("fp.mul", operands()); };

  expressions["fp.sub"] = [this]
  { return function_application_ieee_float_op("fp.sub", operands()); };

  expressions["fp.div"] = [this]
  { return function_application_ieee_float_op("fp.div", operands()); };

  expressions["fp.rem"] = [this]
  {
    auto op = operands();

    // Note that these do not have a rounding mode.
    if(op.size() != 2)
      throw error() << "fp.rem takes three operands";

    if(op[0].type().id() != ID_floatbv || op[1].type().id() != ID_floatbv)
      throw error() << "fp.rem takes FloatingPoint operands";

    if(op[0].type() != op[1].type())
    {
      throw error()
        << "fp.rem takes FloatingPoint operands with matching sort, "
        << "but got " << smt2_format(op[0].type()) << " vs "
        << smt2_format(op[1].type());
    }

    return binary_exprt(op[0], ID_floatbv_rem, op[1]);
  };

  expressions["fp.fma"] = [this]
  {
    auto op = operands();

    if(op.size() != 4)
      throw error() << "fp.fma takes four operands";

    if(
      op[1].type().id() != ID_floatbv || op[2].type().id() != ID_floatbv ||
      op[3].type().id() != ID_floatbv)
    {
      throw error() << "fp.fma takes FloatingPoint operands";
    }

    // op[0] = rounding mode, op[1..3] = FP operands
    return floatbv_fma_exprt(op[1], op[2], op[3], op[0]);
  };

  expressions["fp.roundToIntegral"] = [this]
  {
    auto op = operands();

    if(op.size() != 2)
      throw error() << "fp.roundToIntegral takes two operands";

    if(op[1].type().id() != ID_floatbv)
      throw error() << "fp.roundToIntegral takes a FloatingPoint operand";

    // Note swapped order.
    return floatbv_round_to_integral_exprt(op[1], op[0]);
  };

  expressions["fp.eq"] = [this]
  { return function_application_ieee_float_eq(operands()); };

  expressions["fp.leq"] = [this]
  { return binary_predicate(ID_le, operands()); };

  expressions["fp.lt"] = [this] { return binary_predicate(ID_lt, operands()); };

  expressions["fp.geq"] = [this]
  { return binary_predicate(ID_ge, operands()); };

  expressions["fp.gt"] = [this] { return binary_predicate(ID_gt, operands()); };

  expressions["fp.neg"] = [this] { return unary(ID_unary_minus, operands()); };
}

typet smt2_parsert::function_sort()
{
  std::vector<typet> sorts;

  //  (-> sort+ sort)
  // The last sort is the co-domain.

  while(smt2_tokenizer.peek() != smt2_tokenizert::CLOSE)
  {
    if(smt2_tokenizer.peek() == smt2_tokenizert::END_OF_FILE)
      throw error() << "unexpected end-of-file in a function sort";

    sorts.push_back(sort()); // recursive call
  }

  next_token(); // eat the ')'

  if(sorts.size() < 2)
    throw error() << "expected function sort to have at least 2 type arguments";

  auto codomain = std::move(sorts.back());
  sorts.pop_back();

  return mathematical_function_typet(std::move(sorts), std::move(codomain));
}

typet smt2_parsert::sort()
{
  // a sort is one of the following three cases:
  // SYMBOL
  // ( _ SYMBOL ...
  // ( SYMBOL ...
  auto sort_token = next_token();

  switch(sort_token)
  {
  case smt2_tokenizert::SYMBOL:
    break;

  case smt2_tokenizert::OPEN:
  {
    auto inner_token = next_token();
    if(inner_token != smt2_tokenizert::SYMBOL)
      throw error("expected symbol after '(' in a sort ");

    if(inner_token.text == "_")
    {
      sort_token = next_token();
      if(sort_token != smt2_tokenizert::SYMBOL)
        throw error("expected symbol after '_' in a sort");
    }
    else
    {
      sort_token = std::move(inner_token);
    }
    break;
  }

  case smt2_tokenizert::CLOSE:
  case smt2_tokenizert::NUMERAL:
  case smt2_tokenizert::STRING_LITERAL:
  case smt2_tokenizert::NONE:
  case smt2_tokenizert::KEYWORD:
    throw error() << "unexpected token in a sort: '" << sort_token.text << '\'';

  case smt2_tokenizert::END_OF_FILE:
    throw error() << "unexpected end-of-file in a sort";
  }

  // now we have a SYMBOL
  const auto &token = sort_token.text;

  const auto s_it = sorts.find(token);

  if(s_it == sorts.end())
    throw error() << "unexpected sort: '" << token << '\'';

  return s_it->second();
}

void smt2_parsert::setup_sorts()
{
  sorts["Bool"] = [] { return bool_typet(); };
  sorts["Int"] = [] { return integer_typet(); };
  sorts["Real"] = [] { return real_typet(); };

  sorts["Float16"] = []
  { return ieee_float_spect::half_precision().to_type(); };
  sorts["Float32"] = []
  { return ieee_float_spect::single_precision().to_type(); };
  sorts["Float64"] = []
  { return ieee_float_spect::double_precision().to_type(); };
  sorts["Float128"] = []
  { return ieee_float_spect::quadruple_precision().to_type(); };

  sorts["BitVec"] = [this]
  {
    auto width_token = next_token();
    if(width_token != smt2_tokenizert::NUMERAL)
      throw error("expected numeral as bit-width");

    auto width = std::stoll(width_token.text);

    // eat the ')'
    if(next_token() != smt2_tokenizert::CLOSE)
      throw error("expected ')' at end of sort");

    return unsignedbv_typet(width);
  };

  sorts["FloatingPoint"] = [this]
  {
    auto e_token = next_token();
    if(e_token != smt2_tokenizert::NUMERAL)
      throw error("expected numeral as bit-width");

    const auto width_e = std::stoll(e_token.text);

    auto f_token = next_token();
    if(f_token != smt2_tokenizert::NUMERAL)
      throw error("expected numeral as bit-width");

    const auto width_f = std::stoll(f_token.text);

    // consume the ')'
    if(next_token() != smt2_tokenizert::CLOSE)
      throw error("expected ')' at end of sort");

    return ieee_float_spect(width_f - 1, width_e).to_type();
  };

  sorts["Array"] = [this]
  {
    // this gets two sorts as arguments, domain and range
    auto domain = sort();
    auto range = sort();

    // eat the ')'
    if(next_token() != smt2_tokenizert::CLOSE)
      throw error("expected ')' at end of Array sort");

    // we can turn arrays that map an unsigned bitvector type
    // to something else into our 'array_typet'
    if(domain.id() == ID_unsignedbv)
      return array_typet(range, infinity_exprt(domain));
    else
      throw error("unsupported array sort");
  };

  sorts["->"] = [this] { return function_sort(); };
}

smt2_parsert::signature_with_parameter_idst
smt2_parsert::function_signature_definition()
{
  if(next_token() != smt2_tokenizert::OPEN)
    throw error("expected '(' at beginning of signature");

  if(smt2_tokenizer.peek() == smt2_tokenizert::CLOSE)
  {
    // no parameters
    next_token(); // eat the ')'
    return signature_with_parameter_idst(sort());
  }

  mathematical_function_typet::domaint domain;
  std::vector<irep_idt> parameters;

  while(smt2_tokenizer.peek() != smt2_tokenizert::CLOSE)
  {
    if(next_token() != smt2_tokenizert::OPEN)
      throw error("expected '(' at beginning of parameter");

    auto param_token = next_token();
    if(param_token != smt2_tokenizert::SYMBOL)
      throw error("expected symbol in parameter");

    irep_idt id = param_token.text;
    domain.push_back(sort());
    parameters.push_back(id);

    if(next_token() != smt2_tokenizert::CLOSE)
      throw error("expected ')' at end of parameter");
  }

  next_token(); // eat the ')'

  typet codomain = sort();

  return signature_with_parameter_idst(
    mathematical_function_typet(domain, codomain), parameters);
}

typet smt2_parsert::function_signature_declaration()
{
  if(next_token() != smt2_tokenizert::OPEN)
    throw error("expected '(' at beginning of signature");

  if(smt2_tokenizer.peek() == smt2_tokenizert::CLOSE)
  {
    next_token(); // eat the ')'
    return sort();
  }

  mathematical_function_typet::domaint domain;

  while(smt2_tokenizer.peek() != smt2_tokenizert::CLOSE)
    domain.push_back(sort());

  next_token(); // eat the ')'

  typet codomain = sort();

  return mathematical_function_typet(domain, codomain);
}

void smt2_parsert::command(const std::string &c)
{
  auto c_it = commands.find(c);
  if(c_it == commands.end())
  {
    // silently ignore
    ignore_command();
  }
  else
    c_it->second();
}

void smt2_parsert::setup_commands()
{
  commands["declare-const"] = [this]()
  {
    auto id_token = next_token();
    if(id_token != smt2_tokenizert::SYMBOL)
      throw error("expected a symbol after declare-const");

    irep_idt id = id_token.text;
    auto type = sort();

    add_unique_id(id, exprt(ID_nil, type));
  };

  // declare-var appears to be a synonym for declare-const that is
  // accepted by Z3 and CVC4
  commands["declare-var"] = commands["declare-const"];

  commands["declare-fun"] = [this]()
  {
    auto id_token = next_token();
    if(id_token != smt2_tokenizert::SYMBOL)
      throw error("expected a symbol after declare-fun");

    irep_idt id = id_token.text;
    auto type = function_signature_declaration();

    add_unique_id(id, exprt(ID_nil, type));
  };

  commands["define-const"] = [this]()
  {
    auto id_token = next_token();
    if(id_token != smt2_tokenizert::SYMBOL)
      throw error("expected a symbol after define-const");

    const irep_idt id = id_token.text;

    const auto type = sort();
    const auto value = expression();

    // check type of value
    if(value.type() != type)
    {
      throw error() << "type mismatch in constant definition: expected '"
                    << smt2_format(type) << "' but got '"
                    << smt2_format(value.type()) << '\'';
    }

    // create the entry
    add_unique_id(id, value);
  };

  commands["define-fun"] = [this]()
  {
    auto id_token = next_token();
    if(id_token != smt2_tokenizert::SYMBOL)
      throw error("expected a symbol after define-fun");

    const irep_idt id = id_token.text;

    const auto signature = function_signature_definition();

    // put the parameters into the scope and take care of hiding
    std::vector<std::pair<irep_idt, idt>> hidden_ids;

    for(const auto &pair : signature.ids_and_types())
    {
      auto insert_result =
        id_map.insert({pair.first, idt{idt::PARAMETER, pair.second}});
      if(!insert_result.second) // already there
      {
        auto &id_entry = *insert_result.first;
        hidden_ids.emplace_back(id_entry.first, std::move(id_entry.second));
        id_entry.second = idt{idt::PARAMETER, pair.second};
      }
    }

    // now parse body with parameter ids in place
    auto body = expression();

    // remove the parameter ids
    for(auto &id : signature.parameters)
      id_map.erase(id);

    // restore the hidden ids, if any
    for(auto &hidden_id : hidden_ids)
      id_map.insert(std::move(hidden_id));

    // check type of body
    if(signature.type.id() == ID_mathematical_function)
    {
      const auto &f_signature = to_mathematical_function_type(signature.type);
      if(body.type() != f_signature.codomain())
      {
        throw error() << "type mismatch in function definition: expected '"
                      << smt2_format(f_signature.codomain()) << "' but got '"
                      << smt2_format(body.type()) << '\'';
      }
    }
    else if(body.type() != signature.type)
    {
      throw error() << "type mismatch in function definition: expected '"
                    << smt2_format(signature.type) << "' but got '"
                    << smt2_format(body.type()) << '\'';
    }

    // if there are parameters, this is a lambda
    if(!signature.parameters.empty())
      body = lambda_exprt(signature.binding_variables(), body);

    // create the entry
    add_unique_id(id, std::move(body));
  };

  commands["exit"] = [this]() { exit = true; };
}
