/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "simplify_expr_class.h"

#include "arith_tools.h"
#include "byte_operators.h"
#include "c_types.h"
#include "config.h"
#include "expr_util.h"
#include "invariant.h"
#include "namespace.h"
#include "pointer_expr.h"
#include "pointer_offset_size.h"
#include "simplify_utils.h"
#include "std_expr.h"

#include <algorithm>

/// Returns true if \p object is a symbol or a string literal, or an element
/// at a constant index or a member of such an object.
static bool is_constant_address(const exprt &object)
{
  if(object.id() == ID_symbol || object.id() == ID_string_constant)
    return true;
  else if(object.id() == ID_index)
  {
    const index_exprt &index_expr = to_index_expr(object);
    return index_expr.index().is_constant() &&
           is_constant_address(index_expr.array());
  }
  else if(object.id() == ID_member)
    return is_constant_address(to_member_expr(object).compound());
  else
    return false;
}

/// Returns true if \p expr is made only of constants, the addresses of
/// objects that is_constant_address accepts, conversions of these to pointer
/// types, and structs, unions, arrays, vectors and compound literals of these.
/// Evaluating such an expression has no side effects and cannot fail a
/// check, so the simplifier may drop it.
static bool is_constant_data(const exprt &expr)
{
  if(expr.is_constant() || expr.id() == ID_string_constant)
    return true;
  else if(expr.id() == ID_address_of)
    return is_constant_address(to_address_of_expr(expr).object());
  else if(expr.id() == ID_typecast && expr.type().id() == ID_pointer)
    return is_constant_data(to_typecast_expr(expr).op());
  else if(
    expr.id() == ID_struct || expr.id() == ID_union || expr.id() == ID_array ||
    expr.id() == ID_vector || expr.id() == ID_array_of ||
    expr.id() == ID_empty_union || expr.id() == ID_compound_literal)
  {
    return std::all_of(
      expr.operands().begin(), expr.operands().end(), is_constant_data);
  }
  else
    return false;
}

/// Returns true if \p type is volatile-qualified or has a volatile-qualified
/// member or element, at any depth. Struct and union tags are followed in
/// \p ns.
static bool contains_volatile(const typet &type, const namespacet &ns)
{
  if(type.get_bool(ID_C_volatile))
    return true;
  else if(type.id() == ID_struct_tag || type.id() == ID_union_tag)
    return contains_volatile(
      ns.follow_tag(to_struct_or_union_tag_type(type)), ns);
  else if(type.id() == ID_struct || type.id() == ID_union)
  {
    const auto &components = to_struct_union_type(type).components();
    return std::any_of(
      components.begin(),
      components.end(),
      [&ns](const struct_union_typet::componentt &component)
      { return contains_volatile(component.type(), ns); });
  }
  else if(type.id() == ID_array)
    return contains_volatile(to_array_type(type).element_type(), ns);
  else if(type.id() == ID_vector)
    return contains_volatile(to_vector_type(type).element_type(), ns);
  else if(type.id() == ID_c_bit_field)
    return contains_volatile(to_c_bit_field_type(type).underlying_type(), ns);
  else
    return false;
}

simplify_exprt::resultt<>
simplify_exprt::simplify_member(const member_exprt &expr)
{
  const irep_idt &component_name=
    to_member_expr(expr).get_component_name();

  const exprt &op = expr.compound();

  if(op.id()==ID_with)
  {
    // the following optimization only works on structs,
    // and not on unions

    if(
      op.operands().size() >= 3 &&
      (op.type().id() == ID_struct || op.type().id() == ID_struct_tag))
    {
      exprt::operandst new_operands = op.operands();

      while(new_operands.size() > 1)
      {
        exprt &op1 = new_operands[new_operands.size() - 2];
        exprt &op2 = new_operands[new_operands.size() - 1];

        if(op1.get(ID_component_name)==component_name)
        {
          // found it!
          DATA_INVARIANT(
            op2.type() == expr.type(),
            "member expression type must match component type");

          return op2;
        }
        else // something else, get rid of it
          new_operands.resize(new_operands.size() - 2);
      }

      DATA_INVARIANT(new_operands.size() == 1, "post-condition of loop");

      auto new_member_expr = expr;
      new_member_expr.struct_op() = new_operands.front();
      // do this recursively
      return changed(simplify_member(new_member_expr));
    }
    else if(op.type().id() == ID_union || op.type().id() == ID_union_tag)
    {
      const with_exprt &with_expr=to_with_expr(op);

      if(with_expr.where().get(ID_component_name)==component_name)
      {
        // WITH(s, .m, v).m -> v
        return with_expr.new_value();
      }
    }
  }
  else if(op.id()==ID_update)
  {
    if(
      op.operands().size() == 3 &&
      (op.type().id() == ID_struct || op.type().id() == ID_struct_tag))
    {
      const update_exprt &update_expr=to_update_expr(op);
      const exprt::operandst &designator=update_expr.designator();

      // look at very first designator
      if(designator.size()==1 &&
         designator.front().id()==ID_member_designator)
      {
        if(designator.front().get(ID_component_name)==component_name)
        {
          // UPDATE(s, .m, v).m -> v
          return update_expr.new_value();
        }
        // the following optimization only works on structs,
        // and not on unions
        else if(op.type().id() == ID_struct || op.type().id() == ID_struct_tag)
        {
          // UPDATE(s, .m1, v).m2 -> s.m2
          auto new_expr = expr;
          new_expr.struct_op() = update_expr.old();

          // do this recursively
          return changed(simplify_member(new_expr));
        }
      }
    }
  }
  else if(op.id() == ID_struct)
  {
    // pull out the right member
    const struct_typet &struct_type =
      op.type().id() == ID_struct_tag
        ? ns.follow_tag(to_struct_tag_type(op.type()))
        : to_struct_type(op.type());
    if(struct_type.has_component(component_name))
    {
      std::size_t number = struct_type.component_number(component_name);
      DATA_INVARIANT(
        op.operands().size() > number,
        "struct expression must have sufficiently many operands");
      DATA_INVARIANT(
        op.operands()[number].type() == expr.type(),
        "member expression type must match component type");
      return op.operands()[number];
    }
  }
  else if(
    op.id() == ID_compound_literal && !op.type().get_bool(ID_C_volatile) &&
    !contains_volatile(expr.type(), ns) &&
    is_constant_data(to_unary_expr(op).op()))
  {
    // member(compound_literal(v), .m) -> member(v, .m): read as an rvalue, a
    // compound literal has the value of its initializer v. The struct and
    // union rules keep only the selected member and drop the rest of v, so
    // only unwrap v when it is constant data. Other initializers may have
    // side effects, be volatile reads or need checks (such as a division or
    // a dereference), and a static initializer that uses them is not a
    // constant. Reading a volatile literal, or a member that is or contains
    // a volatile object, is a volatile access and is not a constant either.
    auto new_expr = expr;
    new_expr.struct_op() = to_unary_expr(op).op();
    return changed(simplify_member(new_expr));
  }
  else if(op.id()==ID_byte_extract_little_endian ||
          op.id()==ID_byte_extract_big_endian)
  {
    const auto &byte_extract_expr = to_byte_extract_expr(op);

    if(op.type().id() == ID_struct || op.type().id() == ID_struct_tag)
    {
      // This rewrites byte_extract(s, o, struct_type).member
      // to byte_extract(s, o+member_offset, member_type)

      const struct_typet &struct_type =
        op.type().id() == ID_struct_tag
          ? ns.follow_tag(to_struct_tag_type(op.type()))
          : to_struct_type(op.type());
      const struct_typet::componentt &component=
        struct_type.get_component(component_name);

      if(
        component.is_nil() || component.type().id() == ID_c_bit_field ||
        component.is_boolean())
      {
        return unchanged(expr);
      }

      // add member offset to index
      auto offset_int = member_offset(struct_type, component_name, ns);
      if(!offset_int.has_value())
        return unchanged(expr);

      const exprt &struct_offset = byte_extract_expr.offset();
      exprt member_offset = from_integer(*offset_int, struct_offset.type());
      exprt final_offset =
        simplify_plus(plus_exprt(struct_offset, member_offset));

      byte_extract_exprt result(
        op.id(),
        byte_extract_expr.op(),
        final_offset,
        byte_extract_expr.get_bits_per_byte(),
        expr.type());

      return changed(simplify_byte_extract(result)); // recursive call
    }
    else if(op.type().id() == ID_union || op.type().id() == ID_union_tag)
    {
      // rewrite byte_extract(X, 0).member to X
      // if the type of X is that of the member
      if(byte_extract_expr.offset() == 0)
      {
        const union_typet &union_type =
          op.type().id() == ID_union_tag
            ? ns.follow_tag(to_union_tag_type(op.type()))
            : to_union_type(op.type());
        const typet &subtype = union_type.component_type(component_name);

        if(subtype == byte_extract_expr.op().type())
          return byte_extract_expr.op();
      }
    }
  }
  else if(
    op.id() == ID_union &&
    (op.type().id() == ID_union || op.type().id() == ID_union_tag))
  {
    // trivial?
    if(to_union_expr(op).op().type() == expr.type())
      return to_union_expr(op).op();

    // need to convert!
    auto target_size = pointer_offset_size(expr.type(), ns);

    if(target_size.has_value())
    {
      bitst target_bits = bytes_to_bits(*target_size, config.ansi_c.char_width);
      const auto bits = expr2bits(op, true, ns);

      if(bits.has_value() && bitst{bits->size()} >= target_bits)
      {
        std::string bits_cut =
          std::string(*bits, 0, numeric_cast_v<std::size_t>(target_bits));

        auto tmp = bits2expr(bits_cut, expr.type(), true, ns);

        if(tmp.has_value())
          return std::move(*tmp);
      }
    }
  }
  else if(op.id() == ID_typecast)
  {
    const auto &typecast_expr = to_typecast_expr(op);

    // Try to look through member(cast(x)) if the cast is between structurally
    // identical types:
    if(op.type() == typecast_expr.op().type())
    {
      auto new_expr = expr;
      new_expr.struct_op() = typecast_expr.op();
      return changed(simplify_member(new_expr));
    }

    // Try to translate into an equivalent member (perhaps nested) of the type
    // being cast (for example, this might turn ((struct A)x).field1 into
    // x.substruct.othersubstruct.field2, if field1 and field2 have the same
    // type and offset with respect to x.
    if(op.type().id() == ID_struct || op.type().id() == ID_struct_tag)
    {
      const struct_typet &struct_type =
        op.type().id() == ID_struct_tag
          ? ns.follow_tag(to_struct_tag_type(op.type()))
          : to_struct_type(op.type());
      const auto requested_offset =
        member_offset(struct_type, component_name, ns);
      if(requested_offset.has_value())
      {
        auto equivalent_member = get_subexpression_at_offset(
          typecast_expr.op(), *requested_offset, expr.type(), ns);

        // Guess: turning this into a byte-extract operation is not really an
        // optimisation.
        if(
          equivalent_member.has_value() &&
          equivalent_member.value().id() != ID_byte_extract_little_endian &&
          equivalent_member.value().id() != ID_byte_extract_big_endian)
        {
          auto tmp = equivalent_member.value();
          return changed(simplify_rec(tmp));
        }
      }
    }
  }
  else if(op.id() == ID_let)
  {
    // Push a member operator inside a let binding, to avoid the let bisecting
    // structures we otherwise know how to analyse, such as
    // (let x = 1 in ({x, x})).field1 --> let x = 1 in ({x, x}.field1) -->
    // let x = 1 in x
    member_exprt pushed_in_member = to_member_expr(expr);
    pushed_in_member.op() = to_let_expr(op).where();
    auto new_expr = op;
    to_let_expr(new_expr).where() = pushed_in_member;
    to_let_expr(new_expr).type() = to_let_expr(new_expr).where().type();

    return changed(simplify_rec(new_expr));
  }

  return unchanged(expr);
}

simplify_exprt::resultt<>
simplify_exprt::simplify_member_preorder(const member_exprt &expr)
{
  const exprt &compound = expr.compound();

  if(compound.id() == ID_if)
  {
    if_exprt if_expr = lift_if(expr, 0);
    return changed(simplify_if_preorder(if_expr));
  }
  else
  {
    auto r_it = simplify_rec(compound); // recursive call
    if(r_it.has_changed())
    {
      auto tmp = expr;
      tmp.compound() = r_it.expr;
      return tmp;
    }
  }

  return unchanged(expr);
}
