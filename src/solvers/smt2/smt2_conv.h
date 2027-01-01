/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_SOLVERS_SMT2_SMT2_CONV_H
#define CPROVER_SOLVERS_SMT2_SMT2_CONV_H

#include <util/mp_arith.h>
#include <util/pointer_expr.h>
#include <util/std_expr.h>
#include <util/threeval.h>

#include <cstdint>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <vector>

#if !HASH_CODE
#  include <util/irep_hash_container.h>
#endif

#include <solvers/flattening/boolbv_width.h>
#include <solvers/flattening/pointer_logic.h>
#include <solvers/prop/literal.h>
#include <solvers/stack_decision_procedure.h>

#include "letify.h"

class floatbv_fma_exprt;
class floatbv_typecast_exprt;
class ieee_float_op_exprt;
class floatbv_round_to_integral_exprt;
class shift_exprt;
class union_typet;
class update_bit_exprt;
class update_bits_exprt;

class smt2_convt : public stack_decision_proceduret
{
public:
  enum class solvert
  {
    GENERIC,
    BITWUZLA,
    BOOLECTOR,
    CPROVER_SMT2,
    CVC5,
    MATHSAT,
    YICES,
    Z3
  };

  smt2_convt(
    const namespacet &_ns,
    const std::string &_benchmark,
    const std::string &_notes,
    const std::string &_logic,
    solvert _solver,
    std::ostream &_out);

  ~smt2_convt() override = default;

  bool use_FPA_theory = false;
  bool use_array_of_bool = false;
  bool use_as_const = false;
  bool use_check_sat_assuming = false;
  bool use_datatypes = false;
  bool use_lambda_for_array = false;
  bool emit_set_logic = true;

  exprt handle(const exprt &expr) override;
  void set_to(const exprt &expr, bool value) override;
  exprt get(const exprt &expr) const override;
  std::string decision_procedure_text() const override;
  void print_assignment(std::ostream &out) const override;

  /// Unimplemented
  void push() override;

  /// Currently, only implements a single stack element (no nested contexts)
  void push(const std::vector<exprt> &_assumptions) override;

  /// Currently, only implements a single stack element (no nested contexts)
  void pop() override;

  std::size_t get_number_of_solver_calls() const override;

  static std::string convert_identifier(const irep_idt &identifier);
  static std::string datatype_selector_name(
    const std::string &smt_typename,
    const irep_idt &component_name);
  static std::string datatype_update_name(
    const std::string &smt_typename,
    const irep_idt &component_name);

  /// The distance that SMT-LIB's bvshl, bvlshr or bvashr is given for a shift
  /// by a constant distance (see shift_exprt). A negative bit-vector distance
  /// is read as its bit pattern at the distance's width, a negative integer or
  /// natural one counts as at least the operand's width. Shifting by at least
  /// the operand's width gives the same result whatever the distance, so the
  /// result is capped at that width.
  /// \param distance: the value of the constant distance
  /// \param distance_width: the width of a bit-vector distance; no value for
  ///   an integer or natural distance
  /// \param operand_width: the width of the shifted operand
  /// \return a number from 0 to \p operand_width
  static mp_integer constant_shift_distance(
    const mp_integer &distance,
    std::optional<std::size_t> distance_width,
    std::size_t operand_width);

  /// The index that SMT-LIB's rotate_left or rotate_right is given for a
  /// rotate by a constant distance (see shift_exprt): the distance modulo the
  /// operand's width, where a negative bit-vector distance is read as its bit
  /// pattern at the distance's width, and a negative integer or natural one
  /// gives its remainder from 0 to the width minus 1.
  /// \param distance: the value of the constant distance
  /// \param distance_width: the width of a bit-vector distance; no value for
  ///   an integer or natural distance
  /// \param operand_width: the width of the rotated operand
  /// \return a number from 0 to \p operand_width minus 1; 0 if
  ///   \p operand_width is 0
  static mp_integer constant_rotate_distance(
    const mp_integer &distance,
    std::optional<std::size_t> distance_width,
    std::size_t operand_width);

  void set_converter(irep_idt id, std::function<void(const exprt &)> converter)
  {
    converters[id] = std::move(converter);
  }

protected:
  const namespacet &ns;
  std::ostream &out;
  std::string benchmark, notes, logic;
  solvert solver;
  using converterst = std::
    unordered_map<irep_idt, std::function<void(const exprt &)>, irep_id_hash>;
  converterst converters;

  std::vector<literalt> assumptions;
  boolbv_widtht boolbv_width;

  std::size_t number_of_solver_calls = 0;

  resultt dec_solve(const exprt &) override;

  void write_header();
  /// Writes the end of the SMT file to the `smt_convt::out` stream. These parts
  /// of the output may be changed when using multiple rounds of solving. They
  /// include the following parts of the output file -
  ///  * The object size definitions.
  ///  * The assertions based on the `assumptions` member variable.
  ///  * The `(check-sat)` or `check-sat-assuming` command.
  ///  * A `(get-value |identifier|)` command for each of the identifiers in
  ///    `smt2_convt::smt2_identifiers`.
  ///  * An `(exit)` command.
  void write_footer();

  // tweaks for arrays
  bool use_array_theory(const exprt &);
  void flatten_array(const exprt &);

  // specific expressions go here
  void convert_typecast(const typecast_exprt &expr);
  void convert_floatbv_typecast(const floatbv_typecast_exprt &expr);
  void convert_struct(const struct_exprt &expr);
  void convert_union(const union_exprt &expr);
  void convert_constant(const constant_exprt &expr);
  void convert_relation(const binary_relation_exprt &);
  void convert_is_dynamic_object(const unary_exprt &);
  void convert_plus(const plus_exprt &expr);
  void convert_minus(const minus_exprt &expr);
  void convert_div(const div_exprt &expr);
  void convert_mult(const mult_exprt &expr);
  void convert_rounding_mode_FPA(const exprt &expr);
  void convert_floatbv_plus(const ieee_float_op_exprt &expr);
  void convert_floatbv_minus(const ieee_float_op_exprt &expr);
  void convert_floatbv_div(const ieee_float_op_exprt &expr);
  void convert_floatbv_mult(const ieee_float_op_exprt &expr);
  void convert_floatbv_rem(const binary_exprt &expr);
  void convert_floatbv_fma(const floatbv_fma_exprt &expr);
  void
  convert_floatbv_round_to_integral(const floatbv_round_to_integral_exprt &);
  void convert_mod(const mod_exprt &expr);
  void convert_shift(const shift_exprt &shift_expr);
  void convert_euclidean_mod(const euclidean_mod_exprt &expr);
  void convert_floor_mod(const floor_mod_exprt &expr);
  void convert_index(const index_exprt &expr);
  void convert_member(const member_exprt &expr);

  void convert_with(const with_exprt &expr);
  void convert_update(const update_exprt &);
  void convert_update_bit(const update_bit_exprt &);
  void convert_update_bits(const update_bits_exprt &);

  void convert_expr(const exprt &);
  void convert_type(const typet &);
  void convert_literal(const literalt);
  void convert_string_literal(const std::string &);

  literalt convert(const exprt &expr);
  tvt l_get(literalt l) const;

  // auxiliary methods
  exprt prepare_for_convert_expr(const exprt &expr);
  exprt lower_byte_operators(const exprt &expr);
  void find_symbols(const exprt &expr);
  void find_symbols(const typet &type);
  void find_symbols_rec(const typet &type, std::set<irep_idt> &recstack);

  // letification
  letifyt letify;

  // Parsing solver responses
  constant_exprt parse_literal(const irept &, const typet &type);
  struct_exprt parse_struct(const irept &s, const struct_typet &type);
  exprt parse_union(const irept &s, const union_typet &type);
  /// This function is for parsing array output from SMT solvers
  /// when "(get-value |???|)" returns an array object.
  /// \param s: is the irept parsed from the SMT output
  /// \param type: is the expected type
  /// \returns an exprt that represents the array
  exprt parse_array(const irept &s, const array_typet &type);
  exprt parse_rec(const irept &s, const typet &type);
  /// This function walks the SMT output and populates a
  /// map with index/value pairs for the array
  /// \param operands_map: is a map of the operands to the array
  ///    being constructed indexed by their index.
  /// \param src: is the irept source for the SMT output
  /// \param type: is the type of the array
  void walk_array_tree(
    std::unordered_map<int64_t, exprt> *operands_map,
    const irept &src,
    const array_typet &type);
  std::unordered_map<irep_idt, irept> current_bindings;

  // we use this to build a bit-vector encoding of the FPA theory
  void convert_floatbv(const exprt &expr);
  std::string type2id(const typet &) const;
  std::string floatbv_suffix(const exprt &) const;
  std::set<irep_idt> bvfp_set; // already converted

  // conversion for ID_evaluate, ID_update_state,
  // ID_object_address, ID_field_address, ID_element_address
  std::set<irep_idt> state_fkt_declared;

  class smt2_symbolt : public nullary_exprt
  {
  public:
    smt2_symbolt(const irep_idt &_identifier, const typet &_type)
      : nullary_exprt(ID_smt2_symbol, _type)
    { set(ID_identifier, _identifier); }

    const irep_idt &get_identifier() const
    {
      return get(ID_identifier);
    }
  };

  const smt2_symbolt &to_smt2_symbol(const exprt &expr)
  {
    PRECONDITION(expr.id() == ID_smt2_symbol && !expr.has_operands());
    return static_cast<const smt2_symbolt&>(expr);
  }

  // flattens any non-bitvector type into a bitvector,
  // e.g., booleans, vectors, structs, arrays but also
  // floats when using the FPA theory.
  // unflatten() does the opposite.
  enum class wheret { BEGIN, END };
  /// With the FPA theory, flatten2bv refers to the bit-vectors that
  /// find_symbols has defined for the non-constant floats it reaches. Any
  /// conversion that applies flatten2bv to an operand therefore needs a
  /// matching case in find_symbols_flatten2bv_operands.
  void flatten2bv(const exprt &);
  /// The part of find_symbols for an expression that flatten2bv will be
  /// applied to: defines the bit-vectors of the non-constant floats that
  /// flatten2bv reaches when using the FPA theory.
  void find_symbols_flatten2bv(const exprt &);
  /// Calls find_symbols_flatten2bv on the operands of \p expr that the
  /// conversion of \p expr applies flatten2bv to.
  void find_symbols_flatten2bv_operands(const exprt &);
  void unflatten(wheret, const typet &, unsigned nesting=0);

  // pointers
  pointer_logict pointer_logic;
  void convert_address_of_rec(
    const exprt &expr, const pointer_typet &result_type);

  void define_object_size(const irep_idt &id, const object_size_exprt &expr);

  // keeps track of all non-Boolean symbols and their value
  struct identifiert
  {
    // Only is_bound is read, when declaring the bits of a float (see
    // find_symbols). Otherwise, we just care about (not) having an entry in
    // `identifier_map`.
    bool is_bound;
    typet type;
    exprt value;

    identifiert(typet type, bool is_bound)
      : is_bound(is_bound), type(std::move(type))
    {
      value.make_nil();
    }
  };

  typedef std::unordered_map<irep_idt, identifiert> identifier_mapt;

  identifier_mapt identifier_map;

  // for modeling structs as SMT datatype when use_datatype is set
  //
  // it maintains a map of `struct_typet` or `struct_tag_typet`
  // to datatype names declared in SMT
  typedef std::map<typet, std::string> datatype_mapt;
  datatype_mapt datatype_map;

  /// The layout of an algebraic datatype (ADT), i.e., a struct type that is
  /// encoded as an SMT-LIB datatype with one constructor per alternative, as
  /// computed by \ref adt_layout.
  struct adt_layoutt
  {
    struct constructort
    {
      irep_idt name;
      /// Indices of the components that are the constructor's fields, in
      /// declaration order. Fields of zero width are omitted.
      std::vector<std::size_t> fields;
    };

    /// The constructors, in tag order.
    std::vector<constructort> constructors;
    /// For each component other than the tag (component 0), the index of the
    /// constructor that the component is a field of.
    std::vector<std::size_t> constructor_of;
  };

  /// When the solver supports datatypes, a struct type that has an
  /// `#adt_constructors` (`ID_C_adt_constructors`) annotation is encoded
  /// as an SMT-LIB datatype with one constructor per alternative, instead of
  /// a datatype with a single constructor that has all components as fields.
  /// Front ends that produce such types must follow this layout:
  /// - The annotation has one sub-tree per constructor, in tag order. Each
  ///   has an `ID_name` that is non-empty and unique within the type, and
  ///   an `ID_fields` sub-tree whose sub-trees' ids name the components
  ///   that are the constructor's fields.
  /// - The first component is named `$tag` and has an integer, natural,
  ///   signed or unsigned bit-vector type. Its value is the index of the
  ///   constructor that the value is built with.
  /// - Every other component is a field of exactly one constructor.
  /// - The annotation is a comment, which comparisons of types ignore. The
  ///   same struct type must therefore not also occur with a different
  ///   annotation or without one, which is checked.
  ///
  /// The encoding has the semantics of an algebraic datatype, which differ
  /// from those of a struct:
  /// - Equality compares the constructor and that constructor's fields only.
  /// - A field of another constructor than the value's own has an unspecified
  ///   value, and updating such a field leaves the value unchanged.
  /// - A struct expression whose tag is a constant must use a constructor
  ///   index, which is checked. A value built with a non-constant tag that is
  ///   not a constructor index is built with the last constructor.
  ///
  /// Only this encoding uses the annotation: other parts of CBMC, such as the
  /// simplifier, treat the type as an ordinary struct. Without datatype
  /// support, such types are flattened like any other struct.
  /// \param type: struct type, which must not be a struct tag
  /// \return the layout, or an empty optional when \p type does not have an
  ///   `#adt_constructors` annotation
  std::optional<adt_layoutt> adt_layout(const struct_typet &type) const;
  static std::string adt_constructor_name(
    const std::string &smt_typename,
    const irep_idt &constructor_name);
  void convert_adt_constructor(
    const std::string &smt_typename,
    const adt_layoutt::constructort &constructor,
    const std::function<void(std::size_t)> &convert_component);
  void convert_adt_by_tag(
    const std::string &smt_typename,
    const adt_layoutt &layout,
    const typet &tag_type,
    const std::function<void()> &convert_tag,
    const std::function<void(std::size_t)> &convert_component);
  void convert_adt_value(
    const std::string &smt_typename,
    const adt_layoutt &layout,
    const exprt &tag,
    const std::function<void(std::size_t)> &convert_component);
  void convert_adt_tag(
    const std::string &smt_typename,
    const adt_layoutt &layout,
    const exprt &value,
    const typet &tag_type);
  void convert_adt_with(
    const std::string &smt_typename,
    const struct_typet &struct_type,
    const adt_layoutt &layout,
    const with_exprt &expr);
  void parse_adt(
    const irept &src,
    const struct_typet &type,
    const adt_layoutt &layout,
    struct_exprt &result);

  // for replacing various defined expressions:
  //
  // ID_array_of
  // ID_array
  // ID_string_constant

  typedef std::map<exprt, irep_idt> defined_expressionst;
  defined_expressionst defined_expressions;
  /// The values which boolean identifiers have been `smt2_convt::set_to` or
  /// in other words those which are asserted as true / false in the output
  /// smt2 formula.
  std::unordered_map<irep_idt, bool> set_values;

  std::map<object_size_exprt, irep_idt> object_sizes;

  typedef std::set<std::string> smt2_identifierst;
  smt2_identifierst smt2_identifiers;

  // Boolean part
  std::size_t no_boolean_variables;
  std::vector<bool> boolean_assignment;
};

#endif // CPROVER_SOLVERS_SMT2_SMT2_CONV_H
