/*******************************************************************\

Module: C++ Language Type Checking

Author: Daniel Kroening, kroening@cs.cmu.edu

\*******************************************************************/

/// \file
/// C++ Language Type Checking

#ifndef CPROVER_CPP_CPP_TYPECHECK_RESOLVE_H
#define CPROVER_CPP_CPP_TYPECHECK_RESOLVE_H

#include "cpp_scopes.h"
#include "cpp_template_args.h"

#include <optional>

class cpp_namet;
class code_typet;
class cpp_typecheck_fargst;
class cpp_declarationt;
class cpp_declaratort;
class template_typet;
class symbol_table_baset;

// N5008 [temp.constr.order]/1 + [temp.func.order]: true iff declaration p is
// STRICTLY more constrained than q (p's associated constraints subsume q's
// but not vice versa).  Used by overload resolution and by the
// class-template partial-specialization search
// ([temp.spec.partial.match]/2).
bool template_constraint_strictly_subsumes(
  const symbol_table_baset &symbol_table,
  const cpp_declarationt &p,
  const cpp_declarationt &q);

class cpp_typecheck_resolvet
{
public:
  cpp_typecheck_resolvet(
    class cpp_typecheckt &_cpp_typecheck);

  enum class wantt { VAR, TYPE, BOTH };

  exprt resolve(
    const cpp_namet &cpp_name,
    const wantt want,
    const cpp_typecheck_fargst &fargs,
    bool fail_with_exception=true);

  // Returns the scope as a side-effect as 'current_scope'.
  // Should really return explicitly.
  cpp_scopet &resolve_scope(
    const cpp_namet &cpp_name,
    irep_idt &base_name,
    cpp_template_args_non_tct &template_args);

  /// resolve_scope for a name that is part of a template argument
  /// deduction pattern ([temp.deduct.type]): unlike resolve_scope it keeps
  /// the point of use (original_scope, source_location) of a resolution
  /// that may be in progress on this resolver, whose remaining names are
  /// still looked up from there ([basic.lookup.unqual]/4).
  cpp_scopet &resolve_pattern_scope(
    const cpp_namet &cpp_name,
    irep_idt &base_name,
    cpp_template_args_non_tct &template_args);

  cpp_scopet &resolve_namespace(const cpp_namet &cpp_name);

  /// Clear the static resolve_scope cache. Must be called between
  /// type-checking different translation units.

  void bind_trailing_pack(
    const irept &pattern_with_ellipsis,
    const template_typet &template_type,
    const cpp_template_args_tct &arguments,
    std::size_t first);

  void deduce_trailing_type_pack_pattern(
    const typet &pattern_with_ellipsis,
    const template_typet &template_type,
    const cpp_template_args_tct &arguments,
    std::size_t first);
  typet canonical_function_type(const typet &code);

  /// N5008 [temp.deduct.decl]/1: deduce the template arguments of the
  /// specialization of the function template \p template_symbol that a
  /// declaration of function type \p declared_type (an explicit
  /// specialization) refers to.
  /// \param template_symbol: a function template
  /// \param declared_type: the type-checked function type of the declaration
  /// \param explicit_args: the explicitly specified template arguments
  ///   (some unassigned), or nil
  /// \param location: the location of the declaration
  /// \return the template arguments, or nil if the template has no
  ///   specialization of that type
  cpp_template_args_tct deduce_template_args_from_declaration(
    const symbolt &template_symbol,
    const code_typet &declared_type,
    const irept &explicit_args,
    const source_locationt &location);

  void guess_template_args(
    const typet &template_parameter,
    const typet &desired_type);
  bool guess_template_args_via_alias(
    const cpp_namet &cpp_name,
    const typet &desired_type);
  void guess_template_args_template_id(
    const cpp_namet &cpp_name,
    const typet &desired_type);
  void guess_template_args_simple_name(
    const cpp_namet &cpp_name,
    const typet &desired_type);
  void guess_template_args_compound(
    const typet &template_type,
    const typet &desired_type);
  std::vector<typet> type_arguments_with_packs_expanded(
    const cpp_template_args_non_tct &template_args,
    std::size_t first);

  /// [temp.deduct.type]/8: in class-template partial-specialization
  /// matching ([temp.spec.partial.match]/2), a pattern `const T` does NOT
  /// match a non-const argument -- deduction fails.  Function-call
  /// deduction is more permissive ([temp.deduct.call]/4.1 ignores the
  /// cv-qualification of a reference parameter's referred-to type), so
  /// the strict behaviour is opt-in for the partial-spec matching
  /// sites.  Without it, libc++'s alias-pattern specializations
  ///   tuple_size<__enable_if_tuple_size_imp<const _Tp, ...,
  ///     integral_constant<size_t, sizeof(tuple_size<_Tp>)>>>
  /// bind _Tp to the NON-const argument, and re-type-checking the
  /// pattern then evaluates sizeof(tuple_size<_Tp>) -- re-entering the
  /// very disambiguation in progress, exponentially (~500k candidate
  /// iterations for tuple_size<tuple<int, int>>).
  bool strict_cv_deduction = false;

  void guess_template_args(
    const exprt &template_parameter,
    const exprt &desired_expr);

  void deduce_from_call_arguments(
    const irept::subt &parameters,
    const cpp_typecheck_fargst &fargs,
    exprt::operandst::const_iterator it,
    std::size_t &pack_expansion_size,
    bool &has_non_empty_pack,
    std::vector<typet> &pack_deduced_types,
    const template_typet *template_type = nullptr);

  bool arguments_convertible_to_parameters(
    const typet &function_type,
    const irept::subt &parameters,
    const cpp_typecheck_fargst &fargs);

  void record_deduced_function_parameter_pack(
    const cpp_declarationt &cpp_declaration,
    bool has_non_empty_pack,
    std::size_t pack_expansion_size,
    const std::vector<typet> &pack_deduced_types);

  std::optional<exprt> deduce_without_call_arguments(
    const exprt &expr,
    const cpp_declarationt &cpp_declaration,
    const cpp_typecheck_fargst &fargs);

  void expand_function_parameter_pack(
    const cpp_declaratort &function_declarator,
    const irept::subt &parameters,
    bool variadic_pack_empty,
    const irep_idt &pack_param_name,
    bool has_non_empty_pack,
    std::size_t pack_expansion_size,
    const std::vector<typet> &pack_deduced_types,
    typet &function_type);

  bool substitute_function_type(
    const cpp_declaratort &function_declarator,
    const cpp_typecheck_fargst &fargs,
    typet &function_type);

  bool apply_default_template_arguments(
    const cpp_declarationt &cpp_declaration,
    const symbolt &template_symbol,
    const irept::subt &parameters,
    const irep_idt &member_class_tag,
    bool has_non_empty_pack,
    const std::vector<typet> &pack_deduced_types,
    std::size_t pack_expansion_size,
    cpp_template_args_tct &template_args,
    irep_idt &pack_param_name,
    bool &variadic_pack_empty);

  /// Deduce a function parameter pack ([temp.deduct.type]/10): match the
  /// pack pattern against each remaining desired parameter and record the
  /// element types in the template map for later expansion.
  /// \param pack_decl: pre-conversion cpp_declaration of the pack parameter
  /// \param desired_code_type: the desired (argument) code type
  /// \param start_index: index of the first desired parameter the pack covers
  void deduce_function_parameter_pack(
    const cpp_declarationt &pack_decl,
    const typet &desired_code_type,
    std::size_t start_index);

protected:
  cpp_typecheckt &cpp_typecheck;
  source_locationt source_location;
  cpp_scopet *original_scope;

  /// Pack parameters whose elements were deduced via the derived-to-base
  /// rule ([temp.deduct.call]/4.3): the function parameter is a class
  /// template-id `C<..., P...>` and the call argument is of a class type
  /// *derived* from a specialization of `C`, so the pack `P` is deduced from
  /// the base-class subobject.  In that case build_template_args emits a
  /// single placeholder for `P` and the deduced elements must be expanded to
  /// the full arity (see the expansion in guess_function_template_args);
  /// directly-deduced packs (where the argument is the template itself, not a
  /// derived class) are already handled by the existing machinery and must
  /// not be re-expanded here.  Keyed by the pack parameter's identifier.
  std::set<irep_idt> derived_to_base_deduced_packs;

  // N5008 [temp.deduct.general]/5: the identifiers of the template parameters
  // of the template CURRENTLY being deduced (registered by build_unassigned).
  // Unqualified-name deduction must bind only these; a same-short-name
  // parameter of an unrelated enclosing template (e.g. the caller's `P2` while
  // deducing a member constructor template's own `P2`, std::chrono::duration's
  // converting-constructor shape) must be neither bound nor conflict-checked.
  // Empty means "no active restriction".
  std::set<irep_idt> current_deduction_parameters;

  /// N5008 [temp.deduct.type]/20: the DECLARED types of the non-type
  /// parameters of the template currently being deduced (raw, as written),
  /// keyed by parameter identifier.  A non-type argument `i` of a
  /// template-id pattern P deduces only if its parameter's type is the type
  /// of the corresponding parameter of the template P names.
  std::map<irep_idt, typet> current_deduction_nontype_types;

  /// True while re-deducing against a base-class subobject inside the
  /// derived-to-base branch of guess_template_args, so the pack-matching code
  /// records the deduced pack(s) in \ref derived_to_base_deduced_packs.
  bool deducing_against_base = false;

  typedef std::vector<exprt> resolve_identifierst;

  void instantiate_selected_function_template(
    resolve_identifierst &identifiers,
    const cpp_typecheck_fargst &fargs);

  void convert_identifiers(
    const cpp_scopest::id_sett &id_set,
    const cpp_typecheck_fargst &fargs,
    resolve_identifierst &identifiers);

  exprt convert_template_parameter(
    const cpp_idt &id);

  exprt convert_identifier(
    const cpp_idt &id,
    const cpp_typecheck_fargst &fargs);

  void disambiguate_functions(
    resolve_identifierst &identifiers,
    const cpp_typecheck_fargst &fargs);

  void exact_match_functions(
    resolve_identifierst &identifiers,
    const cpp_typecheck_fargst &fargs);

  /// N5008 [over.match.funcs.general]/4: cv penalty (0 or 1) for selecting a
  /// const member function *template* candidate when called on a non-const
  /// object, recovered from the candidate template's ID_method_qualifier (the
  /// deduced function type of an uninstantiated template_function_instance
  /// carries no `this` parameter, so disambiguate_functions cannot rank it).
  bool member_template_object_viable(
    const exprt &cand,
    const cpp_typecheck_fargst &fargs);

  unsigned member_template_const_penalty(
    const exprt &cand,
    const cpp_typecheck_fargst &fargs);
  /// The ref-qualifier (`&`, `&&` or empty) of member template \p decl.
  static irep_idt member_template_ref_qualifier(const cpp_declarationt &decl);

  void filter(
    resolve_identifierst &identifiers,
    const wantt want);

  typet disambiguate_template_classes(
    const irep_idt &base_name,
    const cpp_scopest::id_sett &id_set,
    const cpp_template_args_non_tct &template_args,
    bool qualified = false);

  static bool alias_leaves_arguments_incomplete(const cpp_declarationt &);

  exprt object_of_naming_class(
    const exprt &object,
    const cpp_idt &identifier,
    const source_locationt &source_location);

  typet resolve_template_alias(
    const irep_idt &base_name,
    const cpp_scopest::id_sett &id_set,
    const cpp_template_args_non_tct &template_args);

  void make_constructors(
    resolve_identifierst &identifiers);

  bool match_template_template_parameter(
    const irep_idt &tmpl_base_name,
    const symbolt &desired_sym,
    const typet &desired_type,
    irep_idt &search_name);

  cpp_declaratort expand_enclosing_class_packs(
    const template_typet &template_type,
    const cpp_declaratort &declarator);

  void expand_value_function_parameter_pack(
    const template_typet &template_type,
    typet &function_type);
  void prefer_more_constrained_members(resolve_identifierst &identifiers);

  void bind_explicit_template_arguments(
    const cpp_declarationt &declaration,
    const irept &stored_args);

  void apply_template_args(
    resolve_identifierst &identifiers,
    const cpp_template_args_non_tct &template_args,
    const cpp_typecheck_fargst &fargs);

  void apply_template_args(
    exprt &expr,
    const cpp_template_args_non_tct &template_args,
    const cpp_typecheck_fargst &fargs);

  void guess_function_template_args(
    resolve_identifierst &identifiers,
    const cpp_typecheck_fargst &fargs);

  void remove_templates(
    resolve_identifierst &identifiers);

  void remove_duplicates(
    resolve_identifierst &identifiers);

  exprt guess_function_template_args(
    const exprt &expr,
    const cpp_typecheck_fargst &fargs);

  bool disambiguate_functions(
    const exprt &expr,
    unsigned &args_distance,
    const cpp_typecheck_fargst &fargs,
    unsigned *cv_distance = nullptr,
    std::vector<unsigned> *cv_per_argument = nullptr);

  void resolve_argument(
    exprt &argument,
    const cpp_typecheck_fargst &fargs);

  exprt do_builtin(
    const irep_idt &base_name,
    const cpp_typecheck_fargst &fargs,
    const cpp_template_args_non_tct &template_args);

  void show_identifiers(
    const irep_idt &base_name,
    const resolve_identifierst &identifiers,
    std::ostream &out);

  /// The associated classes ([basic.lookup.argdep]/3) of the types of the
  /// arguments \p fargs; nothing when an argument's type is unknown (an
  /// overload set, a braced-init-list), as then any class may be associated.
  std::optional<std::set<irep_idt>>
  associated_classes(const cpp_typecheck_fargst &fargs);

  /// Remove the hidden friends ([dcl.meaning.general]/2) of classes that are
  /// not associated with the arguments \p fargs ([basic.lookup.argdep]/4.2).
  void filter_hidden_friends(
    cpp_scopest::id_sett &id_set,
    const cpp_typecheck_fargst &fargs);

  void resolve_with_arguments(
    cpp_scopest::id_sett &id_set,
    const irep_idt &base_name,
    const cpp_typecheck_fargst &fargs);

  void filter_for_named_scopes(cpp_scopest::id_sett &id_set);
  void filter_for_namespaces(cpp_scopest::id_sett &id_set);

  struct matcht
  {
    std::size_t cost;
    std::size_t constrained_args;
    std::size_t repeated_params;
    cpp_template_args_tct specialization_args;
    cpp_template_args_tct full_args;
    irep_idt id;
    // The specialization arguments used to actually instantiate the selected
    // template.  Normally identical to `specialization_args`, but for a
    // partial specialization ending in a parameter pack this holds the pack
    // expanded into one positional argument per deduced element
    // (N5008 [temp.variadic]/9), whereas `specialization_args` (and hence
    // `cost`) keeps the un-expanded form so that partial-ordering selection is
    // not perturbed by the pack arity.
    cpp_template_args_tct instantiation_args;
    matcht(
      cpp_template_args_tct _s_args,
      cpp_template_args_tct _f_args,
      irep_idt _id,
      std::size_t _constrained = 0,
      std::size_t _repeated = 0)
      : cost(_s_args.arguments().size()),
        constrained_args(_constrained),
        repeated_params(_repeated),
        specialization_args(_s_args),
        full_args(_f_args),
        id(_id),
        instantiation_args(_s_args)
    {
    }

    bool operator<(const matcht &other) const
    {
      if(cost != other.cost)
        return cost < other.cost;
      // Prefer more constrained specializations (more non-trivial
      // patterns in the partial specialization arguments).
      if(constrained_args != other.constrained_args)
        return constrained_args > other.constrained_args;
      // Prefer specializations with repeated parameters (equality
      // constraints like <T, T>) over concrete arguments (<T, int>).
      return repeated_params > other.repeated_params;
    }
  };
};

#endif // CPROVER_CPP_CPP_TYPECHECK_RESOLVE_H
