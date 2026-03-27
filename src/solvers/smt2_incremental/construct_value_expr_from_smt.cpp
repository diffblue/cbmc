// Author: Diffblue Ltd.

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/std_expr.h>
#include <util/std_types.h>
#include <util/type.h>

#include <solvers/flattening/pointer_logic.h>
#include <solvers/smt2_incremental/ast/smt_terms.h>
#include <solvers/smt2_incremental/construct_value_expr_from_smt.h>

#include <limits>

class value_expr_from_smt_factoryt : public smt_term_const_downcast_visitort
{
private:
  const typet &type_to_construct;
  const namespacet &ns;
  /// When not null, pointer values are constructed as annotated pointers.
  const smt_object_lookupt *object_lookup;
  std::optional<exprt> result;

  explicit value_expr_from_smt_factoryt(
    const typet &type_to_construct,
    const namespacet &ns,
    const smt_object_lookupt *object_lookup)
    : type_to_construct{type_to_construct},
      ns{ns},
      object_lookup{object_lookup},
      result{}
  {
  }

  /// Pair the pointer value \p value of \p type with the address that it
  /// denotes. The value consists of the object identifier in the upper
  /// `config.bv_encoding.object_bits` bits and the offset in the other bits.
  exprt annotated_pointer(const mp_integer &value, const pointer_typet &type)
  {
    const std::size_t width = type.get_width();
    const std::size_t object_bits = config.bv_encoding.object_bits;
    INVARIANT(
      width > object_bits, "Pointers shall be wider than the object bits.");
    const std::size_t offset_bits = width - object_bits;
    const mp_integer object = value / power(2, offset_bits);
    // the offset is unsigned, as in bv_pointerst
    const bytest offset{value % power(2, offset_bits)};
    const auto lookup = [this](const mp_integer &object) -> const exprt *
    {
      // no object has an identifier that std::size_t cannot represent
      if(object > std::numeric_limits<std::size_t>::max())
        return nullptr;
      return (*object_lookup)(numeric_cast_v<std::size_t>(object));
    };
    return annotated_pointer_constant_exprt{
      integer2bvrep(value, width),
      pointer_expr_for_object(object, offset, type, lookup, ns)};
  }

  void visit(const smt_bool_literal_termt &bool_literal) override
  {
    INVARIANT(
      type_to_construct == bool_typet{},
      "Bool terms may only be used to construct bool typed expressions.");
    result = bool_literal.value() ? (exprt)true_exprt{} : false_exprt{};
  }

  void visit(const smt_identifier_termt &identifier_term) override
  {
    INVARIANT(
      false, "Unexpected conversion of identifier to value expression.");
  }

  void visit(const smt_bit_vector_constant_termt &bit_vector_constant) override
  {
    const auto sort_width = bit_vector_constant.get_sort().bit_width();
    if(
      const auto pointer_type =
        type_try_dynamic_cast<pointer_typet>(type_to_construct))
    {
      INVARIANT(
        pointer_type->get_width() == sort_width,
        "Width of smt bit vector term must match the width of pointer type.");
      if(bit_vector_constant.value() == 0)
      {
        result = null_pointer_exprt{*pointer_type};
      }
      else if(object_lookup != nullptr)
      {
        result = annotated_pointer(bit_vector_constant.value(), *pointer_type);
      }
      else
      {
        // The reason we are manually constructing a constant_exprt here is a
        // limitation in the design of `from_integer`, which only allows it to
        // be used with pointer values of 0 (null pointers).
        result = constant_exprt{
          integer2bvrep(bit_vector_constant.value(), sort_width),
          *pointer_type};
      }
      return;
    }
    if(
      const auto bitvector_type =
        type_try_dynamic_cast<bitvector_typet>(type_to_construct))
    {
      INVARIANT(
        bitvector_type->get_width() == sort_width,
        "Width of smt bit vector term must match the width of bit vector "
        "type.");
      result = from_integer(bit_vector_constant.value(), type_to_construct);
      return;
    }
    if(
      const auto c_enum_tag_type =
        type_try_dynamic_cast<c_enum_tag_typet>(type_to_construct))
    {
      const c_enum_typet &real_type = ns.follow_tag(*c_enum_tag_type);
      INVARIANT(
        to_bitvector_type(real_type.underlying_type()).get_width() ==
          sort_width,
        "Width of smt bit vector term must match the width of bit vector "
        "underlying type of the original c_enum type.");
      result = from_integer(bit_vector_constant.value(), real_type);
      result->type() = type_to_construct;
      return;
    }

    INVARIANT(
      false,
      "construct_value_expr_from_smt for bit vector should not be applied to "
      "unsupported type " +
        type_to_construct.pretty());
  }

  void
  visit(const smt_function_application_termt &function_application) override
  {
    INVARIANT(
      false,
      "Unexpected conversion of function application to value expression.");
  }

  void visit(const smt_forall_termt &forall) override
  {
    INVARIANT(
      false, "Unexpected conversion of forall quantifier to value expression.");
  }

  void visit(const smt_exists_termt &exists) override
  {
    INVARIANT(
      false, "Unexpected conversion of exists quantifier to value expression.");
  }

public:
  /// \brief This function is the complete external interface to this class.
  ///   All construction of this class and construction of expressions should
  ///   be carried out via this function.
  static exprt make(
    const smt_termt &value_term,
    const typet &type_to_construct,
    const namespacet &ns,
    const smt_object_lookupt *object_lookup)
  {
    value_expr_from_smt_factoryt factory{type_to_construct, ns, object_lookup};
    value_term.accept(factory);
    INVARIANT(factory.result.has_value(), "Factory must result in expr value.");
    return *factory.result;
  }
};

exprt construct_value_expr_from_smt(
  const smt_termt &value_term,
  const typet &type_to_construct,
  const namespacet &ns)
{
  return value_expr_from_smt_factoryt::make(
    value_term, type_to_construct, ns, nullptr);
}

exprt construct_value_expr_from_smt(
  const smt_termt &value_term,
  const typet &type_to_construct,
  const namespacet &ns,
  const smt_object_lookupt &object_lookup)
{
  return value_expr_from_smt_factoryt::make(
    value_term, type_to_construct, ns, &object_lookup);
}
