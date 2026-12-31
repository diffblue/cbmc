/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_SOLVERS_FLATTENING_BOOLBV_H
#define CPROVER_SOLVERS_FLATTENING_BOOLBV_H

//
// convert expression to boolean formula
//

#include <util/endianness_map.h>
#include <util/expr.h>
#include <util/mp_arith.h>

#include <solvers/lowering/functions.h>

#include "arrays.h"
#include "boolbv_map.h"
#include "boolbv_width.h"
#include "bv_utils.h" // IWYU pragma: keep

#include <map>
#include <set>
#include <unordered_map>

class binary_overflow_exprt;
class bitreverse_exprt;
class bswap_exprt;
class byte_extract_exprt;
class byte_update_exprt;
class concatenation_exprt;
class extractbit_exprt;
class extractbits_exprt;
class floatbv_fma_exprt;
class floatbv_round_to_integral_exprt;
class floatbv_typecast_exprt;
class ieee_float_op_exprt;
class overflow_result_exprt;
class popcount_exprt;
class power_exprt;
class replication_exprt;
class unary_overflow_exprt;
class union_typet;
class update_bit_exprt;
class update_bits_exprt;

class boolbvt:public arrayst
{
public:
  boolbvt(
    const namespacet &_ns,
    propt &_prop,
    message_handlert &message_handler,
    bool get_array_constraints = false)
    : arrayst(_ns, _prop, message_handler, get_array_constraints),
      unbounded_array(unbounded_arrayt::U_NONE),
      bv_width(_ns),
      bv_utils(_prop),
      functions(*this),
      map(_prop)
  {
  }

  virtual const bvt &convert_bv( // check cache
    const exprt &expr,
    const std::optional<std::size_t> expected_width = {});

  virtual bvt convert_bitvector(const exprt &expr); // no cache

  // overloading
  exprt get(const exprt &expr) const override;

  /// Get the value of \p expr, an array that the array decision procedure
  /// handles (see is_unbounded_array), with a value at every index, as a model
  /// of the SMT-LIB theory of arrays has. get() only has the values at the
  /// indices that the procedure considers. Elsewhere, the array has the value
  /// that its definition gives (following updates, if-then-else expressions
  /// and asserted equalities down to an `array_of` expression), else that of
  /// an `array_of` expression that it equals in the model, else zero. The
  /// elements of an array of arrays have such values in turn.
  /// \return A `with` expression that updates an `array_of` expression, or
  ///   the result of bv_get_unbounded_array if the element type has no zero
  exprt get_array_with_default(const exprt &expr) const;

  void set_to(const exprt &expr, bool value) override;
  void print_assignment(std::ostream &out) const override;
  exprt handle(const exprt &) override;

  void clear_cache() override
  {
    SUB::clear_cache();
    bv_cache.clear();
  }

  void finish_eager_conversion() override
  {
    finish_eager_conversion_quantifiers();
    functions.finish_eager_conversion();
    SUB::finish_eager_conversion();
  }

  enum class unbounded_arrayt { U_NONE, U_ALL, U_AUTO };
  unbounded_arrayt unbounded_array;

  mp_integer get_value(const bvt &bv)
  {
    return get_value(bv, 0, bv.size());
  }

  mp_integer get_value(const bvt &bv, std::size_t offset, std::size_t width);

  const boolbv_mapt &get_map() const
  {
    return map;
  }

  virtual std::size_t boolbv_width(const typet &type) const
  {
    return bv_width(type);
  }

  virtual endianness_mapt
  endianness_map(const typet &type, bool little_endian) const
  {
    return endianness_mapt{type, little_endian, ns};
  }

  virtual endianness_mapt endianness_map(const typet &type) const;

protected:
  boolbv_widtht bv_width;
  bv_utilst bv_utils;

  // uninterpreted functions
  functionst functions;

  // the mapping from identifiers to literals
  boolbv_mapt map;

  // overloading
  literalt convert_rest(const exprt &expr) override;
  virtual bool boolbv_set_equality_to_true(const equal_exprt &expr);

  // NOLINTNEXTLINE(readability/identifiers)
  typedef arrayst SUB;

  bvt conversion_failed(const exprt &expr);

  typedef std::unordered_map<const exprt, bvt, irep_hash> bv_cachet;
  bv_cachet bv_cache;

  bool type_conversion(
    const typet &src_type, const bvt &src,
    const typet &dest_type, bvt &dest);

  virtual literalt convert_bv_rel(const binary_relation_exprt &);
  virtual literalt convert_typecast(const typecast_exprt &expr);
  virtual literalt convert_reduction(const unary_exprt &expr);
  virtual literalt convert_onehot(const unary_exprt &expr);
  virtual literalt convert_extractbit(const extractbit_exprt &expr);
  virtual literalt convert_binary_overflow(const binary_overflow_exprt &expr);
  virtual literalt convert_unary_overflow(const unary_overflow_exprt &expr);
  virtual literalt convert_equality(const equal_exprt &expr);
  virtual literalt convert_verilog_case_equality(
    const binary_relation_exprt &expr);
  virtual literalt convert_ieee_float_rel(const binary_relation_exprt &);
  virtual literalt convert_quantifier(const quantifier_exprt &expr);

  virtual bvt convert_index(const exprt &array, const mp_integer &index);
  virtual bvt convert_index(const index_exprt &expr);
  virtual bvt convert_bswap(const bswap_exprt &expr);
  virtual bvt convert_byte_extract(const byte_extract_exprt &expr);
  virtual bvt convert_byte_update(const byte_update_exprt &expr);
  virtual bvt convert_constraint_select_one(const exprt &expr);
  virtual bvt convert_if(const if_exprt &expr);
  virtual bvt convert_struct(const struct_exprt &expr);
  virtual bvt convert_array(const exprt &expr);
  virtual bvt convert_complex(const complex_exprt &expr);
  virtual bvt convert_complex_real(const complex_real_exprt &expr);
  virtual bvt convert_complex_imag(const complex_imag_exprt &expr);
  virtual bvt convert_array_comprehension(const array_comprehension_exprt &);
  virtual bvt convert_let(const let_exprt &);
  virtual bvt convert_array_of(const array_of_exprt &expr);
  virtual bvt convert_union(const union_exprt &expr);
  virtual bvt convert_empty_union(const empty_union_exprt &expr);
  virtual bvt convert_bv_typecast(const typecast_exprt &expr);
  virtual bvt convert_add_sub(const exprt &expr);
  virtual bvt convert_mult(const mult_exprt &expr);
  virtual bvt convert_div(const div_exprt &expr);
  virtual bvt convert_mod(const mod_exprt &expr);
  virtual bvt convert_floor_mod(const floor_mod_exprt &expr);
  virtual bvt convert_floatbv_op(const ieee_float_op_exprt &);
  virtual bvt convert_floatbv_mod_rem(const binary_exprt &);
  virtual bvt convert_floatbv_fma(const floatbv_fma_exprt &);
  virtual bvt convert_floatbv_typecast(const floatbv_typecast_exprt &expr);
  virtual bvt
  convert_floatbv_round_to_integral(const floatbv_round_to_integral_exprt &);
  virtual bvt convert_member(const member_exprt &expr);
  virtual bvt convert_with(const with_exprt &expr);
  virtual bvt convert_update(const update_exprt &);
  virtual bvt convert_update_bit(const update_bit_exprt &);
  virtual bvt convert_update_bits(const update_bits_exprt &);
  virtual bvt convert_cond(const cond_exprt &);
  virtual bvt convert_shift(const binary_exprt &expr);
  virtual bvt convert_bitwise(const exprt &expr);
  virtual bvt convert_unary_minus(const unary_minus_exprt &expr);
  virtual bvt convert_abs(const abs_exprt &expr);
  virtual bvt convert_concatenation(const concatenation_exprt &expr);
  virtual bvt convert_replication(const replication_exprt &expr);
  virtual bvt convert_constant(const constant_exprt &expr);
  virtual bvt convert_extractbits(const extractbits_exprt &expr);
  virtual bvt convert_symbol(const exprt &expr);
  virtual bvt convert_bv_reduction(const unary_exprt &expr);
  virtual bvt convert_not(const not_exprt &expr);
  virtual bvt convert_power(const power_exprt &expr);
  virtual bvt convert_function_application(
    const function_application_exprt &expr);
  virtual bvt convert_bitreverse(const bitreverse_exprt &expr);
  virtual bvt convert_saturating_add_sub(const binary_exprt &expr);
  virtual bvt convert_overflow_result(const overflow_result_exprt &expr);
  virtual bvt convert_popcount(const popcount_exprt &expr);

  bvt convert_update_bits(bvt src, const exprt &index, const bvt &new_value);

  void convert_with(
    const typet &type,
    const exprt &where,
    const exprt &new_value,
    const bvt &prev_bv,
    bvt &next_bv);

  void convert_with_bv(
    const exprt &index,
    const exprt &new_value,
    const bvt &prev_bv,
    bvt &next_bv);

  void convert_with_array(
    const array_typet &type,
    const exprt &index,
    const exprt &new_value,
    const bvt &prev_bv,
    bvt &next_bv);

  void convert_with_union(
    const union_typet &type,
    const exprt &new_value,
    const bvt &prev_bv,
    bvt &next_bv);

  void convert_with_struct(
    const struct_typet &type,
    const exprt &where,
    const exprt &new_value,
    const bvt &prev_bv,
    bvt &next_bv);

  void convert_update_rec(
    const exprt::operandst &designator,
    std::size_t d,
    const typet &type,
    std::size_t offset,
    const exprt &new_value,
    bvt &bv);

  /// Get the value of \p expr, an array that the array decision procedure
  /// handles: the values of the procedure at the indices that it considers,
  /// and, unless the array has more than MAX_FLATTENED_ARRAY_SIZE elements in
  /// total or a size without a value in the model, the values that the
  /// definition of the array determines at the other indices (see
  /// get_array_element_values). An element that is an array is known if the
  /// value of one of its elements is.
  /// \return An array constant if all elements are known, else an
  ///   `array_list` expression of the known elements
  virtual exprt bv_get_unbounded_array(const exprt &) const;

  /// Get the values of \p expr, an array that the array decision procedure
  /// handles, at the indices that the procedure considers.
  /// \param expr: the array
  /// \param size: the size of the array, if it is known
  /// \param with_default: whether the values of elements that are arrays
  ///   are to be obtained by get_array_with_default
  /// \return A map from indices to values, which may be `unknown`
  std::map<mp_integer, exprt> bv_get_unbounded_array_values(
    const exprt &expr,
    const std::optional<mp_integer> &size,
    bool with_default) const;

  /// Get the value of element \p index of an array that the array decision
  /// procedure handles, recursively for an array of arrays.
  /// \param index: the element
  /// \param with_default: whether to use get_array_with_default for an
  ///   element that is an array
  /// \return The value, which may be nil if the element has no value, or no
  ///   value if no constraint mentions the element.
  std::optional<exprt> bv_get_unbounded_array_element(
    const index_exprt &index,
    bool with_default) const;

  /// Get the value of \p expr, which is not an array. Unlike get(), use the
  /// bit-vector cache, as \p expr may be an index of an array of arrays,
  /// which need not have been converted (then evaluate its operands, except
  /// for arrays).
  /// \return The value, or nil if it is not known.
  exprt bv_get_scalar(const exprt &expr) const;

  /// Record \p equality, an equality of arrays that the array decision
  /// procedure handles that is asserted (outside any context), for
  /// get_array_default_value.
  void record_array_definition(const equal_exprt &equality);

  /// For each array, the arrays that it is asserted to equal.
  std::unordered_multimap<exprt, exprt, irep_hash> array_definitions;

  /// For each array, pairs of an index and an array that the element at that
  /// index is asserted to equal.
  std::unordered_multimap<exprt, std::pair<exprt, exprt>, irep_hash>
    array_element_definitions;

  /// For each array of the array decision procedure (by its number in
  /// `arrays`): the number of an `array_of` expression that the array is
  /// equal to at the indices that the procedure does not consider, following
  /// updates, if-then-else expressions and array equalities that hold in the
  /// current model, if there is one.
  const std::vector<std::optional<std::size_t>> &array_default_sources() const;

  struct array_default_sources_cachet
  {
    std::size_t solver_calls;
    std::size_t equalities;
    std::vector<std::optional<std::size_t>> sources;
  };

  /// Cache of array_default_sources(), for the solver call and the arrays and
  /// array equalities it was computed for
  mutable std::optional<array_default_sources_cachet>
    array_default_sources_cache;

  /// Get the value of the array `array[indices[0]][indices[1]]...` at the
  /// indices that the array decision procedure does not consider. Follow the
  /// definition of the array: the array that an update updates, the case of
  /// an if-then-else that the condition selects, the arrays that it is
  /// asserted to equal, down to an `array_of` expression, whose value
  /// determines it.
  /// \param array: the array
  /// \param indices: the indices into \p array, if any
  /// \param visited: the arrays and indices visited so far
  /// \return The value, or no value if it is not determined
  std::optional<exprt> get_array_default_value(
    const exprt &array,
    const exprt::operandst &indices,
    std::set<std::pair<exprt, exprt::operandst>> &visited) const;

  /// Get the values of the elements of \p array at \p indices that the
  /// definition of \p array determines. Follow the definition: the update
  /// of an element by an update expression, else the array that it updates,
  /// the case of an if-then-else expression that the condition selects, the
  /// value of an `array_of` expression, the element of an array constant,
  /// the arrays that a symbol is asserted to equal, down to a constant or an
  /// expression that has a value in the model (see get_value_if_determined).
  /// Unlike get_array_default_value, elements that this does not determine
  /// have no value.
  /// \param array: an array that the array decision procedure handles
  /// \param indices: the values of the indices
  /// \return A map from indices to the values of those elements that the
  ///   definition determines
  std::map<mp_integer, exprt> get_array_element_values(
    const exprt &array,
    std::set<mp_integer> indices) const;

  /// Get the value of \p index, an element of an array that the array
  /// decision procedure handles, if the model determines it: the value of
  /// the element if a constraint mentions it, else that of an element at the
  /// same index, else what the definition of the array determines (see
  /// get_array_element_values).
  /// \return The value, or no value if it is not determined
  std::optional<exprt>
  get_unbounded_array_element_value(const index_exprt &index) const;

  /// \return Whether the size of \p type, an array type, has a value in the
  ///   model. The size of an array of infinite size has none.
  bool array_size_has_value(const typet &type) const;

  /// Get the value of \p expr if the model determines it: \p expr is a
  /// constant, a constraint mentions it, it is an element of an array that
  /// the array decision procedure handles (see
  /// get_unbounded_array_element_value), it is an array, struct, union,
  /// vector or complex expression of such operands, or it simplifies to a
  /// constant once its operands are replaced by their values. For an array
  /// that the array decision procedure handles, this is get() if that is an
  /// array constant or an `array_list` expression with elements.
  /// \return The value, or no value if it is not determined
  std::optional<exprt> get_value_if_determined(const exprt &expr) const;

  virtual exprt
  bv_get_rec(const exprt &expr, const bvt &bv, std::size_t offset) const;

  exprt bv_get(const bvt &bv, const typet &type) const;
  exprt bv_get_cache(const exprt &expr) const;

  /// Return the model value for \p expr. Unlike get(), this checks the
  /// bitvector cache first so that expressions that were converted to SAT
  /// variables are read from the SAT model rather than symbolically
  /// evaluated. Intended for use by the refinement loop.
  exprt get_value(const exprt &expr) const;

  // unbounded arrays
  bool is_unbounded_array(const typet &type) const override;

  // quantifier instantiations
  class quantifiert
  {
  public:
    quantifiert(exprt _expr, literalt _l)
      : expr(std::move(_expr)), l(std::move(_l))
    {
    }

    exprt expr;
    literalt l;
  };

  typedef std::list<quantifiert> quantifier_listt;
  quantifier_listt quantifier_list;

  void finish_eager_conversion_quantifiers();

  typedef std::vector<std::size_t> offset_mapt;
  offset_mapt build_offset_map(const struct_typet &src);

  // strings
  numberingt<irep_idt> string_numbering;

  // scopes
  std::size_t scope_counter = 0;

  /// create new, unique variables for the given binding
  binding_exprt::variablest fresh_binding(const binding_exprt &);
};

#endif // CPROVER_SOLVERS_FLATTENING_BOOLBV_H
