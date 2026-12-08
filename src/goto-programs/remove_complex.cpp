/*******************************************************************\

Module: Remove 'complex' data type

Author: Daniel Kroening

Date:   September 2014

\*******************************************************************/

/// \file
/// Remove 'complex' data type

#include "remove_complex.h"

#include <util/arith_tools.h>
#include <util/floatbv_expr.h>
#include <util/std_expr.h>

#include "goto_model.h"

static exprt complex_member(const exprt &expr, irep_idt id)
{
  if(expr.id()==ID_struct && expr.operands().size()==2)
  {
    if(id==ID_real)
      return to_binary_expr(expr).op0();
    else if(id==ID_imag)
      return to_binary_expr(expr).op1();
    else
      UNREACHABLE;
  }
  else
  {
    const struct_typet &struct_type=
      to_struct_type(expr.type());
    PRECONDITION(struct_type.components().size() == 2);
    return member_exprt(expr, id, struct_type.components().front().type());
  }
}

static bool have_to_remove_complex(const typet &type);

static bool have_to_remove_complex(const exprt &expr)
{
  if(expr.id()==ID_typecast &&
     to_typecast_expr(expr).op().type().id()==ID_complex &&
     expr.type().id()!=ID_complex)
    return true;

  if(expr.type().id()==ID_complex)
  {
    if(expr.id()==ID_plus || expr.id()==ID_minus ||
       expr.id()==ID_mult || expr.id()==ID_div)
      return true;
    else if(expr.id()==ID_unary_minus)
      return true;
    else if(expr.id()==ID_complex)
      return true;
    else if(expr.id()==ID_typecast)
      return true;
  }

  if(expr.id()==ID_complex_real)
    return true;
  else if(expr.id()==ID_complex_imag)
    return true;

  if(have_to_remove_complex(expr.type()))
     return true;

  for(const auto &op : expr.operands())
  {
    if(have_to_remove_complex(op))
      return true;
  }

  return false;
}

static bool have_to_remove_complex(const typet &type)
{
  if(type.id()==ID_struct || type.id()==ID_union)
  {
    for(const auto &c : to_struct_union_type(type).components())
      if(have_to_remove_complex(c.type()))
        return true;
  }
  else if(type.id()==ID_pointer ||
          type.id()==ID_vector ||
          type.id()==ID_array)
    return have_to_remove_complex(to_type_with_subtype(type).subtype());
  else if(type.id()==ID_complex)
    return true;

  return false;
}

/// removes complex data type
static void remove_complex(typet &);

static void remove_complex(exprt &expr)
{
  if(!have_to_remove_complex(expr))
    return;

  if(expr.id()==ID_typecast)
  {
    auto const &typecast_expr = to_typecast_expr(expr);
    if(typecast_expr.op().type().id() == ID_complex)
    {
      if(typecast_expr.type().id() == ID_complex)
      {
        // complex to complex
      }
      else
      {
        // cast complex to non-complex is (T)__real__ x
        complex_real_exprt complex_real_expr(typecast_expr.op());

        expr = typecast_exprt(complex_real_expr, typecast_expr.type());
      }
    }
  }

  if(expr.id() == ID_floatbv_typecast)
  {
    auto const &typecast_expr = to_floatbv_typecast_expr(expr);
    if(
      typecast_expr.op().type().id() == ID_complex &&
      typecast_expr.type().id() != ID_complex)
    {
      // cast complex to non-complex is (T)__real__ x
      expr = floatbv_typecast_exprt{
        complex_real_exprt{typecast_expr.op()},
        typecast_expr.rounding_mode(),
        typecast_expr.type()};
    }
  }

  Forall_operands(it, expr)
    remove_complex(*it);

  if(expr.type().id()==ID_complex)
  {
    // The arithmetic operations, also those for which
    // adjust_float_expressions has bound the rounding mode (as front-ends
    // do for what they evaluate during translation): their components
    // round with the same mode.
    const bool has_rounding_mode =
      expr.id() == ID_floatbv_plus || expr.id() == ID_floatbv_minus ||
      expr.id() == ID_floatbv_mult || expr.id() == ID_floatbv_div;
    const irep_idt operation = expr.id() == ID_floatbv_plus    ? ID_plus
                               : expr.id() == ID_floatbv_minus ? ID_minus
                               : expr.id() == ID_floatbv_mult  ? ID_mult
                               : expr.id() == ID_floatbv_div   ? ID_div
                                                               : expr.id();
    const exprt rounding_mode = has_rounding_mode
                                  ? to_ieee_float_op_expr(expr).rounding_mode()
                                  : nil_exprt{};
    auto arithmetic =
      [&rounding_mode](const exprt &lhs, const irep_idt &id, const exprt &rhs)
    {
      if(rounding_mode.is_nil())
        return exprt{binary_exprt{lhs, id, rhs}};
      return exprt{ieee_float_op_exprt{
        lhs,
        id == ID_plus    ? ID_floatbv_plus
        : id == ID_minus ? ID_floatbv_minus
        : id == ID_mult  ? ID_floatbv_mult
                         : ID_floatbv_div,
        rhs,
        rounding_mode}};
    };

    if(operation == ID_plus || operation == ID_minus)
    {
      // plus and mult are n-ary expressions, but front-ends currently ensure
      // that we only see them as binary ones
      PRECONDITION(has_rounding_mode || expr.operands().size() == 2);
      const exprt &lhs = expr.operands()[0];
      const exprt &rhs = expr.operands()[1];
      // do component-wise:
      // x+y -> complex(x.r+y.r,x.i+y.i)
      struct_exprt struct_expr(
        {arithmetic(
           complex_member(lhs, ID_real),
           operation,
           complex_member(rhs, ID_real)),
         arithmetic(
           complex_member(lhs, ID_imag),
           operation,
           complex_member(rhs, ID_imag))},
        expr.type());

      struct_expr.op0().add_source_location() = expr.source_location();
      struct_expr.op1().add_source_location()=expr.source_location();

      expr=struct_expr;
    }
    else if(operation == ID_mult)
    {
      // plus and mult are n-ary expressions, but front-ends currently ensure
      // that we only see them as binary ones
      PRECONDITION(has_rounding_mode || expr.operands().size() == 2);
      exprt lhs_real = complex_member(expr.operands()[0], ID_real);
      exprt lhs_imag = complex_member(expr.operands()[0], ID_imag);
      exprt rhs_real = complex_member(expr.operands()[1], ID_real);
      exprt rhs_imag = complex_member(expr.operands()[1], ID_imag);

      struct_exprt struct_expr{
        {arithmetic(
           arithmetic(lhs_real, ID_mult, rhs_real),
           ID_minus,
           arithmetic(lhs_imag, ID_mult, rhs_imag)),
         arithmetic(
           arithmetic(lhs_imag, ID_mult, rhs_real),
           ID_plus,
           arithmetic(lhs_real, ID_mult, rhs_imag))},
        expr.type()};

      struct_expr.op0().add_source_location() = expr.source_location();
      struct_expr.op1().add_source_location() = expr.source_location();

      expr = struct_expr;
    }
    else if(operation == ID_div)
    {
      exprt lhs_real = complex_member(expr.operands()[0], ID_real);
      exprt lhs_imag = complex_member(expr.operands()[0], ID_imag);
      exprt rhs_real = complex_member(expr.operands()[1], ID_real);
      exprt rhs_imag = complex_member(expr.operands()[1], ID_imag);

      const exprt numerator_real = arithmetic(
        arithmetic(lhs_real, ID_mult, rhs_real),
        ID_plus,
        arithmetic(lhs_imag, ID_mult, rhs_imag));
      const exprt numerator_imag = arithmetic(
        arithmetic(lhs_imag, ID_mult, rhs_real),
        ID_minus,
        arithmetic(lhs_real, ID_mult, rhs_imag));

      const exprt denominator = arithmetic(
        arithmetic(rhs_real, ID_mult, rhs_real),
        ID_plus,
        arithmetic(rhs_imag, ID_mult, rhs_imag));

      struct_exprt struct_expr{
        {arithmetic(numerator_real, ID_div, denominator),
         arithmetic(numerator_imag, ID_div, denominator)},
        expr.type()};

      struct_expr.op0().add_source_location() = expr.source_location();
      struct_expr.op1().add_source_location() = expr.source_location();

      expr = struct_expr;
    }
    else if(expr.id()==ID_unary_minus)
    {
      auto const &unary_minus_expr = to_unary_minus_expr(expr);
      // do component-wise:
      // -x -> complex(-x.r,-x.i)
      struct_exprt struct_expr(
        {unary_minus_exprt(complex_member(unary_minus_expr.op(), ID_real)),
         unary_minus_exprt(complex_member(unary_minus_expr.op(), ID_imag))},
        unary_minus_expr.type());

      struct_expr.op0().add_source_location() =
        unary_minus_expr.source_location();

      struct_expr.op1().add_source_location() =
        unary_minus_expr.source_location();

      expr=struct_expr;
    }
    else if(expr.id()==ID_complex)
    {
      auto const &complex_expr = to_complex_expr(expr);
      auto struct_expr = struct_exprt(
        {complex_expr.real(), complex_expr.imag()}, complex_expr.type());
      struct_expr.add_source_location() = complex_expr.source_location();
      expr.swap(struct_expr);
    }
    else if(expr.id() == ID_floatbv_typecast)
    {
      // as below, with the rounding mode that adjust_float_expressions
      // has bound
      auto const &typecast_expr = to_floatbv_typecast_expr(expr);
      const typet subtype = to_complex_type(typecast_expr.type()).subtype();
      const exprt &rounding_mode = typecast_expr.rounding_mode();
      const exprt &op = typecast_expr.op();

      struct_exprt struct_expr{
        op.type().id() == ID_struct
          ? exprt::
              operandst{floatbv_typecast_exprt{complex_member(op, ID_real), rounding_mode, subtype}, floatbv_typecast_exprt{complex_member(op, ID_imag), rounding_mode, subtype}}
          : exprt::
              operandst{floatbv_typecast_exprt{op, rounding_mode, subtype}, from_integer(0, subtype)},
        typecast_expr.type()};
      struct_expr.op0().add_source_location() = typecast_expr.source_location();
      struct_expr.op1().add_source_location() = typecast_expr.source_location();
      expr = struct_expr;
    }
    else if(expr.id()==ID_typecast)
    {
      auto const &typecast_expr = to_typecast_expr(expr);
      typet subtype = to_complex_type(typecast_expr.type()).subtype();

      if(typecast_expr.op().type().id() == ID_struct)
      {
        // complex to complex -- do typecast per component

        struct_exprt struct_expr(
          {typecast_exprt(complex_member(typecast_expr.op(), ID_real), subtype),
           typecast_exprt(
             complex_member(typecast_expr.op(), ID_imag), subtype)},
          typecast_expr.type());

        struct_expr.op0().add_source_location() =
          typecast_expr.source_location();

        struct_expr.op1().add_source_location() =
          typecast_expr.source_location();

        expr=struct_expr;
      }
      else
      {
        // non-complex to complex
        struct_exprt struct_expr(
          {typecast_exprt(typecast_expr.op(), subtype),
           from_integer(0, subtype)},
          typecast_expr.type());
        struct_expr.add_source_location() = typecast_expr.source_location();

        expr=struct_expr;
      }
    }
  }

  if(expr.id()==ID_complex_real)
  {
    expr = complex_member(to_complex_real_expr(expr).op(), ID_real);
  }
  else if(expr.id()==ID_complex_imag)
  {
    expr = complex_member(to_complex_imag_expr(expr).op(), ID_imag);
  }

  remove_complex(expr.type());
}

/// removes complex data type
static void remove_complex(typet &type)
{
  if(!have_to_remove_complex(type))
    return;

  if(type.id()==ID_struct || type.id()==ID_union)
  {
    struct_union_typet &struct_union_type=
      to_struct_union_type(type);
    for(struct_union_typet::componentst::iterator
        it=struct_union_type.components().begin();
        it!=struct_union_type.components().end();
        it++)
    {
      remove_complex(it->type());
    }
  }
  else if(type.id()==ID_pointer ||
          type.id()==ID_vector ||
          type.id()==ID_array)
  {
    remove_complex(to_type_with_subtype(type).subtype());
  }
  else if(type.id()==ID_complex)
  {
    remove_complex(to_complex_type(type).subtype());

    // Replace by a struct with two members.
    // The real part goes first.
    struct_typet struct_type(
      {{ID_real, to_complex_type(type).subtype()},
       {ID_imag, to_complex_type(type).subtype()}});
    struct_type.add_source_location()=type.source_location();

    type = std::move(struct_type);
  }
}

/// removes complex data type
static void remove_complex(symbolt &symbol)
{
  remove_complex(symbol.value);
  remove_complex(symbol.type);
}

/// removes complex data type
static void remove_complex(symbol_table_baset &symbol_table)
{
  for(auto it = symbol_table.begin(); it != symbol_table.end(); ++it)
    remove_complex(it.get_writeable_symbol());
}

/// removes complex data type
static void remove_complex(
  goto_functionst::goto_functiont &goto_function)
{
  for(auto &i : goto_function.body.instructions)
    i.transform([](exprt e) -> std::optional<exprt> {
      if(have_to_remove_complex(e))
      {
        remove_complex(e);
        return e;
      }
      else
        return {};
    });
}

/// removes complex data type
static void remove_complex(goto_functionst &goto_functions)
{
  for(auto &gf_entry : goto_functions.function_map)
    remove_complex(gf_entry.second);
}

/// removes complex data type
void remove_complex(
  symbol_table_baset &symbol_table,
  goto_functionst &goto_functions)
{
  remove_complex(symbol_table);
  remove_complex(goto_functions);
}

/// removes complex data type
void remove_complex(goto_modelt &goto_model)
{
  remove_complex(goto_model.symbol_table, goto_model.goto_functions);
}
