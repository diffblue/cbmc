// Author: Diffblue Ltd.

/// \file
/// Decision procedure with incremental SMT2 solving.

#ifndef CPROVER_SOLVERS_SMT2_INCREMENTAL_SMT2_INCREMENTAL_DECISION_PROCEDURE_H
#define CPROVER_SOLVERS_SMT2_INCREMENTAL_SMT2_INCREMENTAL_DECISION_PROCEDURE_H

#include <util/expr.h> // Needed for `exprt` values. IWYU pragma: keep
#include <util/message.h>

#include <solvers/smt2_incremental/ast/smt_terms.h>
#include <solvers/smt2_incremental/encoding/struct_encoding.h>
#include <solvers/smt2_incremental/object_tracking.h>
#include <solvers/smt2_incremental/smt_is_dynamic_object.h>
#include <solvers/smt2_incremental/smt_object_size.h>
#include <solvers/smt2_incremental/type_size_mapping.h>
#include <solvers/stack_decision_procedure.h>

#include <memory>
#include <unordered_map>

class namespacet;
class smt_base_solver_processt; // IWYU pragma: keep
class string_constantt;
class union_tag_typet;

class smt2_incremental_decision_proceduret final
  : public stack_decision_proceduret
{
public:
  /// \param _ns: Namespace for looking up the expressions which symbol_exprts
  ///   relate to.
  /// \param solver_process:
  ///   The smt2 solver process communication interface.
  /// \param message_handler:
  ///   The messaging system to be used for logging purposes.
  explicit smt2_incremental_decision_proceduret(
    const namespacet &_ns,
    std::unique_ptr<smt_base_solver_processt> solver_process,
    message_handlert &message_handler);

  // Implementation of public decision_proceduret member functions.
  exprt handle(const exprt &expr) override;
  exprt get(const exprt &expr) const override;
  void print_assignment(std::ostream &out) const override;
  std::string decision_procedure_text() const override;
  std::size_t get_number_of_solver_calls() const override;
  void set_to(const exprt &expr, bool value) override;

  // Implementation of public stack_decision_proceduret member functions.
  void push(const std::vector<exprt> &assumptions) override;
  void push() override;
  void pop() override;

  /// Gets the value of \p descriptor from the solver and returns the solver
  /// response expressed as an exprt of type \p type. This is an implementation
  /// detail of the `get(exprt)` member function.
  std::optional<exprt>
  get_expr(const smt_termt &descriptor, const typet &type) const;
  std::optional<exprt>
  get_expr(const smt_termt &struct_term, const struct_tag_typet &type) const;
  std::optional<exprt>
  get_expr(const smt_termt &union_term, const union_tag_typet &type) const;
  std::optional<exprt>
  get_expr(const smt_termt &array, const array_typet &type) const;

protected:
  // Implementation of protected decision_proceduret member function.
  resultt dec_solve(const exprt &) override;
  /// \brief Defines a function of array sort and asserts the element values
  /// from `array_exprt` or `array_of_exprt`.
  /// \details
  ///   The new array function identifier is added to the
  ///   `expression_identifiers` map.
  /// \note Statically fails if the template type is not a `array_exprt` or
  /// `array_of_exprt`.
  template <typename t_exprt>
  void define_array_function(const t_exprt &array);
  /// \brief Generate and send to the SMT solver clauses asserting that each
  /// array element is as specified by \p array.
  void initialize_array_elements(
    const array_exprt &array,
    const smt_identifier_termt &array_identifier);
  /// \brief Generate and send to the SMT solver a clause asserting that each
  ///   array element is the fill value of \p array.
  /// \details
  ///   If the fill value is a literal, this defines the array using the
  ///   constant-array form `((as const (Array I E)) v)`. This is
  ///   quantifier-free, and avoids the `unknown` results that cvc5 gives for
  ///   the quantified form in combination with arrays and bit vectors. cvc5
  ///   requires the `--arrays-exp` option for constant arrays, and rejects
  ///   constant arrays whose value is not a literal. Any other fill value is
  ///   therefore encoded as
  ///   `(forall ((i I)) (= (select array i) v))`, which requires the `ALL`
  ///   logic.
  ///   The non-incremental SMT2 back-end does not use constant arrays with Z3,
  ///   because of https://github.com/Z3Prover/z3/issues/9550. That problem has
  ///   only been reproduced with small index sorts, whereas C arrays have
  ///   64-bit indices; and this back-end does not know which solver it talks
  ///   to.
  void initialize_array_elements(
    const array_of_exprt &array,
    const smt_identifier_termt &array_identifier);
  void initialize_array_elements(
    const string_constantt &string,
    const smt_identifier_termt &array_identifier);
  /// \brief Defines any functions which \p expr depends on, which have not yet
  ///   been defined, along with their dependencies in turn.
  void define_dependent_functions(const exprt &expr);
  /// If a function has not been defined for handling \p expr, then a new
  /// function is defined. If the corresponding function exists already, then
  /// no action is taken.
  void ensure_handle_for_expr_defined(const exprt &expr);
  /// \brief Add objects in \p expr to object_map if needed and convert to smt.
  /// \note This function is non-const because it mutates the object_map.
  smt_termt convert_expr_to_smt(const exprt &expr);
  void define_index_identifiers(const exprt &expr);
  /// In the case where lowering passes insert instances of the anonymous
  /// `nondet_padding_exprt`, these need functions declaring for each instance.
  /// These instances are then substituted for the function identifier in order
  /// to free the solver to choose a non-det value.
  exprt substitute_defined_padding(exprt expr);
  /// Sends the solver the definitions of the object sizes and dynamic memory
  /// statuses.
  void define_object_properties();
  /// Performs a combination of transformations which reduces the set of
  /// possible expression forms by expressing these in terms of the remaining
  /// language features.
  exprt lower(exprt expression) const;
  /// \brief Lower floating-point operations to bit-vector expressions.
  /// \details Traverses \p expression bottom-up and replaces float-specific
  ///   sub-expressions (e.g., ieee_float_equal, floatbv_plus) with their
  ///   bit-vector equivalents using \ref float_bvt::convert. These encodings
  ///   refer to some of their sub-expressions many times, and would yield
  ///   terms of exponential size as trees. Each sub-expression of an encoding
  ///   that has more than one parent is therefore replaced by a symbol, which
  ///   is recorded in `shared_definitions`, unless the encoding is within an
  ///   expression that binds variables (a quantifier, a lambda, an array
  ///   comprehension or a let), as the symbols are defined outside of it.
  /// \param expression: The expression to lower.
  /// \param in_binder: Whether \p expression is within an expression that
  ///   binds variables.
  /// \return The lowered expression.
  exprt lower_floatbv(exprt expression, bool in_binder = false) const;
  /// The lowering passes of `lower` that follow `lower_floatbv`, which the
  /// definitions in `shared_definitions` need as well.
  exprt lower_after_floatbv(exprt expression) const;
  /// \return A fresh identifier for a symbol in `shared_definitions`, which
  ///   is neither the name of a symbol in `ns` nor in `identifier_table`.
  irep_idt make_shared_identifier() const;
  /// Definitions of the symbols that `lower_floatbv` introduces for shared
  /// sub-expressions, by identifier of the symbol. Each definition has been
  /// lowered completely. `define_dependent_functions` sends the definition
  /// of a symbol (as `define-fun`) before the first command that uses the
  /// symbol, and after the definitions it depends on. The member is mutable
  /// as `lower` is also called by the const member `get`: getting the value
  /// of an expression that has not been set or handled may add definitions
  /// that are never sent, and `get` then finds no identifier for the
  /// expression and evaluates its operands instead.
  mutable std::unordered_map<irep_idt, exprt> shared_definitions;
  /// Results of `lower_floatbv`, by the expression whose operands have been
  /// lowered, so that lowering the same expression again (in `set_to`,
  /// `handle` or `get`) yields the same symbols, rather than new ones.
  mutable std::unordered_map<exprt, exprt, irep_hash> lowered_floatbv_cache;
  std::optional<smt_termt> get_identifier(const exprt &expr) const;

  /// Namespace for looking up the expressions which symbol_exprts relate to.
  /// This includes the symbols defined outside of the decision procedure but
  /// does not include any additional SMT function identifiers introduced by the
  /// decision procedure.
  const namespacet &ns;
  /// The number of times `dec_solve()` has been called.
  size_t number_of_solver_calls;
  /// \brief For handling the lifetime of and communication with the separate
  ///   SMT solver process.
  /// \note This may be mocked for unit testing purposes.
  std::unique_ptr<smt_base_solver_processt> solver_process;
  /// For reporting errors, warnings and debugging information back to the user.
  messaget log;
  /// Generators of sequences of uniquely identifying numbers used for naming
  /// SMT functions introduced by the decision procedure.
  class sequencet
  {
    size_t next_id = 0;

  public:
    size_t operator()()
    {
      return next_id++;
    }
  };
  sequencet handle_sequence, array_sequence, index_sequence, padding_sequence;
  /// Numbers the identifiers that `make_shared_identifier` generates. It is
  /// mutable, as `lower`, and therefore `lower_floatbv`, are const.
  mutable sequencet shared_sequence;
  /// When the `handle(exprt)` member function is called, the decision procedure
  /// commands the SMT solver to define a new function corresponding to the
  /// given expression. The mapping of the expressions to the function
  /// identifiers is stored in this map so that when there is as subsequent
  /// `get(exprt)` call for the same expression, the function identifier can be
  /// requested from the solver, rather than reconverting the expression.
  std::unordered_map<exprt, smt_identifier_termt, irep_hash>
    expression_handle_identifiers;
  /// As part of the decision procedure's overall translation of CBMCs `exprt`s
  /// into SMT terms, some subexpressions are substituted for separate SMT
  /// functions. This map associates these sub-expressions to the identifiers of
  /// the separated functions. This applies to `symbol_exprt` where it is fairly
  /// natural to define the value of the symbol using a separate function, but
  /// also to the expressions which define entire arrays. This includes
  /// `array_exprt` for example and will additionally include other similar
  /// array expressions when support for them is implemented.
  std::unordered_map<exprt, smt_identifier_termt, irep_hash>
    expression_identifiers;
  /// This maps from the unsorted/untyped string/symbol for the identifiers
  /// which we have declared in SMT solver to the corresponding sorted/typed
  /// `smt_identifier_termt`. This enables type checking the parse trees of
  /// responses received back from the solver. It is required because without
  /// the definitive sorts we would need to attempt to infer the sorts of
  /// identifiers from the surrounding terms which would be a looser check with
  /// a more complex implementation.
  std::unordered_map<irep_idt, smt_identifier_termt> identifier_table;
  /// This map is used to track object related state. See documentation in
  /// object_tracking.h for details.
  smt_object_mapt object_map;
  /// The size of each object and the dynamic object stus is separately defined
  /// as a pre-solving step. `object_properties_defined[object ID]` is set to
  /// true for objects where the size has been defined. This is used to avoid
  /// defining the size of the same object multiple times in the case where
  /// multiple rounds of solving are carried out.
  std::vector<bool> object_properties_defined;
  /// Implementation of the SMT formula for the object size function. This is
  /// stateful because it depends on the configuration of the number of object
  /// bits and how many bits wide the size type is configured to be.
  smt_object_sizet object_size_function;
  /// Implementation of the SMT formula for the dynamic object status lookup
  /// function. This is stateful because it depends on the configuration of the
  /// number of object bits and how many bits wide the size type is configured
  /// to be.
  smt_is_dynamic_objectt is_dynamic_object_function;
  /// Precalculated type sizes used for pointer arithmetic.
  type_size_mapt pointer_sizes_map;
  struct_encodingt struct_encoding;
};

#endif // CPROVER_SOLVERS_SMT2_INCREMENTAL_SMT2_INCREMENTAL_DECISION_PROCEDURE_H
