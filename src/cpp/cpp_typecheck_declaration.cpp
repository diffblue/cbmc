/*******************************************************************\

Module: C++ Language Type Checking

Author: Daniel Kroening, kroening@cs.cmu.edu

\********************************************************************/

/// \file
/// C++ Language Type Checking

#include <util/c_types.h>
#include <util/simplify_expr.h>
#include <util/symbol.h>
#include <util/symbol_table_base.h>

#include "cpp_convert_type.h"
#include "cpp_declarator_converter.h"
#include "cpp_sfinae_context.h"
#include "cpp_template_type.h"
#include "cpp_typecheck.h"
#include "cpp_typecheck_fargs.h"
#include "cpp_util.h"

#include <algorithm>
#include <functional>
#include <set>

/// N5008 [over.match.class.deduct]/3: class template argument deduction for
/// an alias template A whose defining-type-id is a simple-template-id
/// `C<args>` uses guides derived from those of C, restricted by the
/// constraint that A's arguments are deducible from the guide's result
/// ([over.match.class.deduct]/4).  Implemented as: the arguments of the
/// pattern `C<args>` that do not depend on A's template parameters (`3' in
/// `Arr<T, 3>') are the deduced template arguments of the guides' return type
/// and are substituted into the guides formed from C's constructors; C's
/// remaining arguments are deduced from \p args; then A's template
/// parameters (types, non-types and a trailing pack expansion) are deduced
/// by matching `C<args>` against the result, and the result is accepted only
/// when A<those arguments> denotes it.  A guide of C whose result does not
/// have the form of A's defining-type-id is thereby rejected, as by the
/// constraint.  Not implemented: substituting into explicit deduction guides
/// of C, and a guide that C's own deduction ranks below another but whose
/// substituted form would be viable for A (deduction then fails where a full
/// implementation of /3 could succeed, it never deduces a different type).
std::optional<typet> cpp_typecheckt::deduce_alias_template_arguments(
  const cpp_scopet::id_sett &id_set,
  const std::vector<exprt> &args,
  bool copy_initialization)
{
  for(const auto *id : id_set)
  {
    if(id->id_class != cpp_idt::id_classt::TEMPLATE)
      continue;
    const symbolt *alias_symbol = symbol_table.lookup(id->identifier);
    if(
      alias_symbol == nullptr ||
      alias_symbol->type.id() != ID_cpp_declaration ||
      !to_cpp_declaration(alias_symbol->type).is_template_alias())
    {
      continue;
    }
    const cpp_declarationt &alias = to_cpp_declaration(alias_symbol->type);
    if(alias.declarators().size() != 1)
      continue;
    typet defining_type = alias.declarators().front().merge_type(alias.type());
    cpp_convert_plain_type(defining_type, get_message_handler());
    if(defining_type.id() != ID_cpp_name)
      continue;
    const cpp_namet &pattern = to_cpp_name(defining_type);
    if(
      pattern.get_sub().empty() ||
      pattern.get_sub().back().id() != ID_template_args)
    {
      continue;
    }
    const irept::subt &pattern_args =
      pattern.get_sub().back().find(ID_arguments).get_sub();

    // the alias's template parameters
    struct alias_parametert
    {
      irep_idt name;
      bool is_type;
      bool is_pack;
    };
    std::vector<alias_parametert> parameters;
    for(const auto &parameter : alias.template_type().template_parameters())
    {
      const bool is_type = parameter.id() == ID_type;
      const std::string name = id2string(
        is_type ? parameter.type().get(ID_identifier)
                : parameter.get(ID_identifier));
      const auto sep = name.rfind("::");
      parameters.push_back(
        {sep == std::string::npos ? name : name.substr(sep + 2),
         is_type,
         parameter.get_bool(ID_ellipsis)});
    }
    if(parameters.empty())
      continue;

    // the parameter a pattern argument consists of, if any; a parsed template
    // argument that may be a type or an expression is `ambiguous', its type
    // is the candidate type-id
    const auto parameter_named =
      [&parameters](const irept &pa) -> std::optional<std::size_t>
    {
      const irept &pa_name =
        pa.id() == ID_type || pa.id() == ID_ambiguous ? pa.find(ID_type) : pa;
      if(
        pa_name.id() != ID_cpp_name || pa_name.get_sub().size() != 1 ||
        pa_name.get_sub().front().id() != ID_name)
      {
        return {};
      }
      const irep_idt &n = pa_name.get_sub().front().get(ID_identifier);
      for(std::size_t p = 0; p < parameters.size(); ++p)
      {
        if(parameters[p].name == n)
          return p;
      }
      return {};
    };
    const auto is_pack_expansion = [](const irept &pa) {
      return pa.get_bool(ID_ellipsis) || pa.find(ID_type).get_bool(ID_ellipsis);
    };
    std::function<bool(const irept &)> mentions_parameter =
      [&](const irept &node)
    {
      if(node.id() == ID_name)
      {
        for(const auto &p : parameters)
        {
          if(p.name == node.get(ID_identifier))
            return true;
        }
      }
      for(const auto &sub : node.get_sub())
      {
        if(mentions_parameter(sub))
          return true;
      }
      for(const auto &named : node.get_named_sub())
      {
        if(mentions_parameter(named.second))
          return true;
      }
      return false;
    };

    // the arguments are expressions of this context
    std::vector<exprt> typed_args;
    for(const auto &a : args)
    {
      exprt arg = a;
      if(arg.type().is_nil() || arg.type().id().empty())
        typecheck_expr(arg);
      typed_args.push_back(arg);
    }

    // [over.match.class.deduct]/3: deducing the template arguments of the
    // return type C<...> of C's guides from the defining-type-id fixes those
    // that do not depend on A's parameters; a pack expansion ends the
    // deduction (a non-trailing one makes it fail, [temp.deduct.type]/9)
    exprt::operandst prebound;
    bool supported = true;
    {
      cpp_save_scopet save_scope(cpp_scopes);
      const auto scope_it = cpp_scopes.id_map.find(id->identifier);
      if(scope_it != cpp_scopes.id_map.end() && scope_it->second != nullptr)
        cpp_scopes.go_to(scope_it->second->get_parent());
      for(const auto &pa : pattern_args)
      {
        if(is_pack_expansion(pa))
          break;
        if(mentions_parameter(pa))
          prebound.push_back(nil_exprt{});
        else if(pa.id() == ID_constant)
          prebound.push_back(static_cast<const exprt &>(pa));
        else if(pa.id() == ID_type)
        {
          exprt type_argument{ID_type};
          type_argument.type() = static_cast<const typet &>(pa.find(ID_type));
          try
          {
            typecheck_type(type_argument.type());
          }
          catch(...)
          {
            supported = false;
            break;
          }
          prebound.push_back(std::move(type_argument));
        }
        else
        {
          // deduced with the others; the check below rejects a mismatch
          prebound.push_back(nil_exprt{});
        }
      }
    }
    while(!prebound.empty() && prebound.back().is_nil())
      prebound.pop_back();
    if(!supported)
      continue;

    // deduce C's arguments in the alias's scope
    std::optional<typet> deduced;
    {
      cpp_save_scopet save_scope(cpp_scopes);
      const auto scope_it = cpp_scopes.id_map.find(id->identifier);
      if(scope_it != cpp_scopes.id_map.end() && scope_it->second != nullptr)
        cpp_scopes.go_to(scope_it->second->get_parent());
      cpp_namet class_name = pattern;
      class_name.get_sub().pop_back();
      try
      {
        deduced = deduce_class_template_arguments(
          class_name, typed_args, copy_initialization, false, prebound);
      }
      catch(...)
      {
        deduced.reset();
      }
    }
    if(!deduced.has_value() || deduced->id() != ID_struct_tag)
      continue;

    // [over.match.class.deduct]/4: deduce A's arguments from the result --
    // a pattern argument that is one of A's parameters takes the result's
    // corresponding argument, a trailing pack expansion the remaining ones
    const symbolt *class_symbol =
      symbol_table.lookup(to_struct_tag_type(*deduced).get_identifier());
    if(class_symbol == nullptr)
      continue;
    const irept &result_args_irep =
      class_symbol->type.find(ID_C_template_arguments);
    if(result_args_irep.is_nil())
      continue;
    const auto &result_args =
      static_cast<const cpp_template_args_tct &>(result_args_irep).arguments();
    std::vector<std::optional<exprt::operandst>> bound(parameters.size());
    for(std::size_t i = 0; i < pattern_args.size(); ++i)
    {
      const auto p = parameter_named(pattern_args[i]);
      if(!p.has_value())
        continue;
      exprt::operandst value;
      if(parameters[*p].is_pack)
      {
        if(
          !is_pack_expansion(pattern_args[i]) || i + 1 != pattern_args.size() ||
          i > result_args.size())
        {
          supported = false;
          break;
        }
        value.assign(result_args.begin() + i, result_args.end());
      }
      else if(
        i >= result_args.size() ||
        (result_args[i].id() == ID_type) != parameters[*p].is_type)
      {
        supported = false;
        break;
      }
      else
        value.push_back(result_args[i]);
      if(bound[*p].has_value() && *bound[*p] != value)
      {
        supported = false;
        break;
      }
      bound[*p] = std::move(value);
    }
    const auto is_bound = [](const std::optional<exprt::operandst> &b)
    { return b.has_value(); };
    if(!supported || !std::all_of(bound.begin(), bound.end(), is_bound))
      continue;

    // A<deduced arguments> must denote the result (the non-parameter parts
    // of the pattern must match)
    cpp_namet alias_id = cpp_namet{alias_symbol->base_name};
    irept template_args{ID_template_args};
    irept &arguments = template_args.add(ID_arguments);
    for(const auto &b : bound)
    {
      for(const auto &argument : *b)
        arguments.get_sub().push_back(argument);
    }
    alias_id.get_sub().push_back(template_args);
    typet alias_type =
      static_cast<const typet &>(static_cast<const irept &>(alias_id));
    try
    {
      cpp_save_scopet save_scope(cpp_scopes);
      const auto scope_it = cpp_scopes.id_map.find(id->identifier);
      if(scope_it != cpp_scopes.id_map.end() && scope_it->second != nullptr)
        cpp_scopes.go_to(scope_it->second->get_parent());
      typecheck_type(alias_type);
    }
    catch(...)
    {
      continue;
    }
    if(alias_type == *deduced)
      return deduced;
  }
  return {};
}

std::optional<typet> cpp_typecheckt::deduce_class_template_arguments(
  const cpp_namet &class_template_name,
  const std::vector<exprt> &args,
  bool copy_initialization,
  bool braced_list,
  const exprt::operandst &prebound)
{
  // [dcl.type.simple]/3: deduction only applies to a class-template-id
  // written *without* a template-argument-list.
  for(const auto &sub : class_template_name.get_sub())
    if(sub.id() == ID_template_args)
      return {};
  // argument-dependent lookup finds no class template
  // ([basic.lookup.argdep]/4: only functions and function templates)
  if(class_template_name.is_argument_dependent_lookup_only())
    return {};

  // The name must denote a class template.  A class that is itself not a
  // template but has a constructor template (e.g. libstdc++'s
  // `__max_size_type`, with `template<class T> __max_size_type(T)`) also has a
  // TEMPLATE-classed scope entry, but that entry is a *function* template; it
  // does not make `C{...}` a class-template-argument-deduction context
  // ([dcl.type.simple]/3 applies only to a class template).  Require the
  // entry to denote an actual class template, so an ordinary construction of
  // such a class (notably `C{...}` written inside C's own members, where the
  // injected-class-name makes the constructor template visible under the bare
  // name) falls through to a normal constructor call instead.
  const cpp_idt *template_id = nullptr;
  cpp_scopet::id_sett id_set;
  {
    // The base name is looked up in the current scope; for a qualified
    // class-template-id (e.g. `std::optional`) first resolve the qualification
    // to its scope and look the base name up there.  Without this, CTAD for a
    // qualified class template failed (`std::optional(x)` -> "found no match").
    cpp_save_scopet save_scope(cpp_scopes);
    if(class_template_name.is_qualified())
    {
      try
      {
        cpp_typecheck_resolvet resolver(*this);
        irep_idt qbase;
        cpp_template_args_non_tct qargs;
        resolver.resolve_scope(class_template_name, qbase, qargs);
        // N5008 [namespace.qual]/2: qualified lookup in a namespace also
        // considers its inline namespaces (libc++'s std::__1::vector)
        id_set = cpp_scopes.current_scope().lookup(
          qbase, cpp_scopet::QUALIFIED, cpp_idt::id_classt::TEMPLATE);
      }
      catch(...)
      {
        return {};
      }
    }
    else
    {
      id_set = cpp_scopes.current_scope().lookup(
        class_template_name.get_base_name(), cpp_scopet::RECURSIVE);
    }

    for(const auto *id : id_set)
    {
      if(id->id_class != cpp_idt::id_classt::TEMPLATE)
        continue;
      const symbolt *id_sym = symbol_table.lookup(id->identifier);
      if(
        id_sym != nullptr && id_sym->type.id() == ID_cpp_declaration &&
        to_cpp_declaration(id_sym->type).is_class_template())
      {
        template_id = id;
        break;
      }
    }
  }
  if(template_id == nullptr)
    return deduce_alias_template_arguments(id_set, args, copy_initialization);

  // The template's type parameters, noting a trailing parameter pack.
  std::vector<bool> param_is_pack;
  {
    const symbolt &sym = lookup(template_id->identifier);
    const auto &tmpl_type =
      static_cast<const template_typet &>(sym.type.find(ID_template_type));
    for(const auto &p : tmpl_type.template_parameters())
      if(p.id() == ID_type)
        param_is_pack.push_back(p.get_bool(ID_ellipsis));
  }
  const std::size_t n_type_params = param_is_pack.size();
  const bool has_pack = n_type_params != 0 && param_is_pack.back();

  // Type-check the initializer arguments to obtain their types.  An
  // argument that has already been type-checked (the function-call
  // route type-checks arguments before re-routing to CTAD; a lowered
  // aggregate VALUE has no second-round handler) is used as-is.
  std::vector<typet> arg_types;
  std::vector<bool> arg_is_lvalue;
  std::vector<exprt> typed_args;
  for(const auto &a : args)
  {
    exprt arg = a;
    // (a functional cast `W<short>{3}' or `static_cast<W<char> &&>(w)'
    // carries its type in parsed form -- a cpp_name, possibly under a
    // frontend reference -- before it is type-checked)
    const auto parsed_type = [](const typet &t)
    {
      const typet *u = &t;
      while(u->id() == ID_frontend_pointer || u->id() == ID_pointer)
      {
        if(u->id() == ID_frontend_pointer)
          return true;
        u = &to_type_with_subtype(*u).subtype();
      }
      return u->id() == ID_cpp_name;
    };
    if(
      arg.type().is_nil() || arg.type().id().empty() || parsed_type(arg.type()))
    {
      typecheck_expr(arg);
    }
    arg_types.push_back(arg.type());
    arg_is_lvalue.push_back(arg.get_bool(ID_C_lvalue));
    typed_args.push_back(std::move(arg));
  }

  // N5008 [temp.deduct.call]/2-3 adjustments of A before deducing
  // against a (hypothetical or explicit) guide's parameter P
  // ([over.match.class.deduct]/1: each guide deduces as a function
  // call): when P is NOT a reference, an array argument decays to a
  // pointer, a function to a function pointer, and top-level cv is
  // dropped; when P is a FORWARDING reference and the argument an
  // lvalue, A is `lvalue reference to A`.  Without the decay,
  // constructor-pattern deduction (e.g. `wrap(base_, 1)` with a member
  // of type int(&)[1] against `wrap(I, int)`) yielded wrap<int[1]>
  // instead of wrap<int*>; the mistyped member broke the goto program
  // downstream (simplify_rec postcondition).
  const auto adjust_deduction_arg =
    [](const typet &pattern, const typet &arg_type, bool is_lvalue)
  {
    const bool pattern_is_ref = pattern.id() == ID_frontend_pointer &&
                                (pattern.get_bool(ID_C_reference) ||
                                 pattern.get_bool(ID_C_rvalue_reference));
    typet at = arg_type;
    if(!pattern_is_ref)
    {
      if(is_reference(at))
        at = to_reference_type(at).base_type();
      if(at.id() == ID_array)
        at = pointer_type(to_array_type(at).element_type());
      else if(at.id() == ID_code)
        at = pointer_type(at);
      at.remove(ID_C_constant);
    }
    else if(
      pattern.get_bool(ID_C_rvalue_reference) &&
      to_type_with_subtype(pattern).subtype().id() == ID_cpp_name &&
      is_lvalue && !is_reference(at) && !is_rvalue_reference(at))
    {
      at = reference_type(at);
    }
    return at;
  };

  // N5008 [over.match.class.deduct]/3: for an alias template, the template
  // arguments that its defining-type-id fixes (\p prebound) are substituted
  // into the guides formed from the constructors before deduction; bind them
  // in the template map that deduction starts from
  const auto bind_prebound = [this, &prebound](const template_typet &tt)
  {
    const auto &tparams = tt.template_parameters();
    for(std::size_t i = 0; i < prebound.size() && i < tparams.size(); ++i)
    {
      if(prebound[i].is_nil())
        continue;
      exprt value = prebound[i];
      const typet &parameter_type = tparams[i].type();
      if(
        tparams[i].id() != ID_type && value.id() != ID_type &&
        (parameter_type.id() == ID_signedbv ||
         parameter_type.id() == ID_unsignedbv ||
         parameter_type.id() == ID_bool || parameter_type.id() == ID_c_bool))
      {
        value = typecast_exprt::conditional_cast(value, parameter_type);
        simplify(value, *this);
      }
      template_map.set(tparams[i], value);
    }
  };
  // ... a guide parameter whose type then depends on no template parameter
  // left to deduce takes no part in deduction; its argument converts to it
  const auto fixed_by_prebound =
    [&prebound](const typet &pattern, const template_typet &tt)
  {
    if(prebound.empty())
      return false;
    std::set<irep_idt> free_names;
    const auto &tparams = tt.template_parameters();
    for(std::size_t i = 0; i < tparams.size(); ++i)
    {
      if(i < prebound.size() && prebound[i].is_not_nil())
        continue;
      const std::string id = id2string(
        tparams[i].id() == ID_type ? tparams[i].type().get(ID_identifier)
                                   : tparams[i].get(ID_identifier));
      const auto sep = id.rfind("::");
      free_names.insert(sep == std::string::npos ? id : id.substr(sep + 2));
    }
    std::function<bool(const irept &)> mentions_free = [&](const irept &node)
    {
      if(node.id() == ID_name && free_names.count(node.get(ID_identifier)) != 0)
        return true;
      for(const auto &sub : node.get_sub())
      {
        if(mentions_free(sub))
          return true;
      }
      for(const auto &named : node.get_named_sub())
      {
        if(mentions_free(named.second))
          return true;
      }
      return false;
    };
    return !mentions_free(pattern);
  };

  // Explicit deduction guides ([temp.deduct.guide], [over.match.class.deduct]):
  // a guide is one of the entries the class name resolves to whose declarator
  // was flagged at parse time (its constructor-like declaration carried a
  // trailing return type) and whose declaration type is the guided
  // specialization `C<...>`.  For the first guide whose parameter count matches
  // the argument count, deduce the guide's own template parameters from the
  // argument types ([temp.deduct.type]) and instantiate the guide's return
  // type, yielding the deduced specialization.  This honours guides that
  // transform the arguments (`S(T) -> S<T*>`), add fixed arguments
  // (`P(T) -> P<T, int>`) or ignore leading parameters (`V(int, T) -> V<T>`),
  // none of which the positional fallback below can express.
  //
  // N5008 [over.match.class.deduct]/1: the guides are candidates of an
  // overload resolution.  Of those that deduce and convert the arguments,
  // the one with the better conversions ([over.match.best.general]/2.1)
  // or else the more specialized one (/2.5, [temp.func.order]) is chosen:
  // libstdc++'s `span(_Type (&)[_ArrayExtent]) -> span<_Type,
  // _ArrayExtent>' over `span(_Range &&)' for an array.  When the
  // conversions cannot be formed for any of them, the first guide that
  // deduces is used.
  struct guide_candidatet
  {
    typet guided;
    const cpp_declarationt *guide;
    irep_idt identifier;
    // per argument, the rank and the cv tie-break of its conversion
    std::vector<std::pair<unsigned, unsigned>> conversions;
  };
  // N5008 [over.match.class.deduct]/2, [over.match.list]/1.1: for a
  // braced-init-list, the guides from initializer-list constructors are
  // tried first, and the others only if none of those is viable (they are
  // not even substituted: a default template argument of `vec(It, It, A)'
  // naming `traits<It>::value_type' instantiated traits<int> for
  // `vec v{1, 2, 3}')
  if(braced_list && !ctad_initializer_list_phase)
  {
    struct phase_guardt
    {
      bool &flag;
      explicit phase_guardt(bool &_flag) : flag(_flag)
      {
        flag = true;
      }
      ~phase_guardt()
      {
        flag = false;
      }
    } phase_guard{ctad_initializer_list_phase};
    const std::optional<typet> from_initializer_list =
      deduce_class_template_arguments(
        class_template_name,
        typed_args,
        copy_initialization,
        braced_list,
        prebound);
    if(from_initializer_list.has_value())
      return from_initializer_list;
  }
  std::vector<guide_candidatet> viable_guides;
  std::optional<typet> first_deduced_guide;
  for(const auto *gid : id_set)
  {
    // the explicit guides are not initializer-list constructors
    if(ctad_initializer_list_phase)
      break;
    if(gid->id_class != cpp_idt::id_classt::TEMPLATE)
      continue;
    const symbolt *gsym = symbol_table.lookup(gid->identifier);
    if(gsym == nullptr || !gsym->type.get_bool(ID_is_template))
      continue;
    const cpp_declarationt &guide = to_cpp_declaration(gsym->type);
    if(
      guide.declarators().empty() ||
      !guide.declarators().front().get_bool("#is_deduction_guide"))
      continue;

    // The guide's parameter types are the deduction patterns.
    std::vector<typet> pattern_types;
    // parameters from the first one with a default argument on
    std::size_t first_defaulted = 0;
    for(const auto &p :
        guide.declarators().front().type().find(ID_parameters).get_sub())
    {
      if(p.id() != ID_cpp_declaration)
        continue;
      const cpp_declarationt &pdecl =
        to_cpp_declaration(static_cast<const exprt &>(p));
      if(pdecl.declarators().empty())
        pattern_types.push_back(pdecl.type());
      else
        pattern_types.push_back(
          pdecl.declarators().front().merge_type(pdecl.type()));
      if(
        pdecl.declarators().empty() ||
        pdecl.declarators().front().value().is_nil())
      {
        first_defaulted = pattern_types.size();
      }
    }
    // N5008 [temp.deduct.call]/1: a trailing function parameter pack `P...'
    // deduces P from each of the remaining arguments -- libstdc++'s
    // `tuple(_UTypes...) -> tuple<_UTypes...>' and `array(_Tp, _Up...) ->
    // array<..., 1 + sizeof...(_Up)>'.  Only a pack of a bare template
    // parameter taken by value is supported.
    std::optional<typet> pack_pattern;
    if(has_trailing_function_parameter_pack(guide) && !pattern_types.empty())
    {
      pack_pattern = pattern_types.back();
      pattern_types.pop_back();
      first_defaulted = std::min(first_defaulted, pattern_types.size());
      if(
        pack_pattern->id() != ID_cpp_name ||
        to_cpp_name(*pack_pattern).has_template_args() ||
        to_cpp_name(*pack_pattern).is_qualified() ||
        pattern_types.size() > arg_types.size())
      {
        continue;
      }
    }
    // N5008 [over.match.viable]/2.3: a guide with more parameters than
    // arguments is viable if each further parameter has a default argument
    // (libstdc++'s `vector(_InputIterator, _InputIterator, _Allocator =
    // _Allocator()) -> vector<...>'); those take no part in deduction
    else if(
      pattern_types.size() < arg_types.size() ||
      first_defaulted > arg_types.size())
    {
      continue;
    }
    else
      pattern_types.resize(arg_types.size());

    auto scope_it = cpp_scopes.id_map.find(gid->identifier);
    if(scope_it == cpp_scopes.id_map.end() || scope_it->second == nullptr)
      continue;

    std::optional<typet> guided;
    {
      // Deduce in the guide's own template scope, with a saved template map
      // so the caller's deduction state is left untouched.
      cpp_save_scopet save_scope(cpp_scopes);
      cpp_saved_template_mapt saved_map(template_map);
      cpp_scopes.go_to(*scope_it->second);
      template_map.build_unassigned(guide.template_type());

      cpp_typecheck_resolvet resolver(*this);
      bool deduced_ok = true;
      // the deduced elements of a trailing parameter pack
      std::vector<typet> pack_elements;
      try
      {
        for(std::size_t i = 0; i < pattern_types.size(); ++i)
        {
          // N5008 [temp.deduct.call]/3: "If P is a reference type, the type
          // referred to by P is used for type deduction" -- libstdc++'s
          // `span(_Type (&)[_ArrayExtent])' deduces from an array, and
          // `span(array<_Type, _ArrayExtent> &)' from a std::array (a
          // reference to a bare template parameter is matched as written,
          // as for the constructors' guides below).
          const typet &pattern = pattern_types[i];
          const bool reference_to_compound =
            pattern.id() == ID_frontend_pointer &&
            (pattern.get_bool(ID_C_reference) ||
             pattern.get_bool(ID_C_rvalue_reference)) &&
            !(to_type_with_subtype(pattern).subtype().id() == ID_cpp_name &&
              !to_cpp_name(to_type_with_subtype(pattern).subtype())
                 .has_template_args() &&
              !to_cpp_name(to_type_with_subtype(pattern).subtype())
                 .is_qualified());
          if(reference_to_compound)
          {
            typet argument = arg_types[i];
            if(is_reference(argument) || is_rvalue_reference(argument))
              argument = to_reference_type(argument).base_type();
            resolver.guess_template_args(
              to_type_with_subtype(pattern).subtype(), argument);
            continue;
          }
          // e.g. libc++'s guide
          //   take_view(_Range&&, ...) -> take_view<all_t<_Range>>
          // deduces _Range = int(&)[1] from an array lvalue (the
          // forwarding-reference rule; all_t preserves the reference).
          resolver.guess_template_args(
            pattern_types[i],
            adjust_deduction_arg(
              pattern_types[i], arg_types[i], arg_is_lvalue[i]));
        }
        if(pack_pattern.has_value())
        {
          irep_idt pack_id;
          for(const auto *id : cpp_scopes.current_scope().lookup(
                to_cpp_name(*pack_pattern).get_base_name(),
                cpp_scopet::RECURSIVE,
                cpp_idt::id_classt::TEMPLATE_PARAMETER))
          {
            pack_id = id->identifier;
          }
          if(pack_id.empty())
            throw 0;
          for(std::size_t i = pattern_types.size(); i < arg_types.size(); ++i)
          {
            pack_elements.push_back(adjust_deduction_arg(
              *pack_pattern, arg_types[i], arg_is_lvalue[i]));
          }
          template_map.set_pack_size(pack_id, pack_elements.size());
          template_map.pack_args_map[pack_id] = pack_elements;
          if(!pack_elements.empty())
            template_map.type_map[pack_id] = pack_elements.front();
        }
      }
      catch(...)
      {
        deduced_ok = false;
      }

      // [temp.deduct.general]/5: a template parameter of the guide that is
      // not deduced takes its default argument, in which the deduced ones
      // are substituted (`class _Allocator = allocator<_ValT>')
      if(deduced_ok)
      {
        for(const auto &tparam : guide.template_type().template_parameters())
        {
          if(
            tparam.id() != ID_type || !tparam.has_default_argument() ||
            tparam.get_bool(ID_ellipsis))
          {
            continue;
          }
          const irep_idt &tid = tparam.type().get(ID_identifier);
          const typet current = template_map.lookup_type(tid);
          if(current.is_not_nil() && current.id() != ID_unassigned)
            continue;
          // a substitution failure in the default argument
          // (`typename = _RequireInputIter<_InputIterator>' with an int)
          // removes the guide ([temp.deduct.general]/8)
          const auto errors_before =
            get_message_handler().get_message_count(messaget::M_ERROR);
          bool failed = false;
          {
            sfinae_contextt sfinae_guard{*this};
            template_arg_candidate_matchingt matching_guard{*this};
            try
            {
              exprt value = tparam.default_argument();
              typecheck_type(value.type());
              if(
                get_message_handler().get_message_count(messaget::M_ERROR) !=
                errors_before)
              {
                failed = true;
              }
              else
                template_map.set(tparam, value);
            }
            catch(...)
            {
              failed = true;
            }
          }
          if(failed)
          {
            deduced_ok = false;
            break;
          }
        }
      }

      if(
        deduced_ok && !template_map.build_template_args(guide.template_type())
                         .has_unassigned())
      {
        // Instantiate the guide's return type with the deduced parameters.
        // A substitution failure in it -- an unsatisfied constraint of an
        // alias template, libstdc++'s `span(_Range &&) -> span<
        // remove_reference_t<ranges::range_reference_t<_Range &>>>' for an
        // argument that is no range -- removes the guide
        // ([temp.deduct.general]/8, [over.match.class.deduct]/1).
        typet ret = guide.type();
        const auto errors_before =
          get_message_handler().get_message_count(messaget::M_ERROR);
        try
        {
          sfinae_contextt sfinae_guard{*this};
          typecheck_type(ret);
          if(
            get_message_handler().get_message_count(messaget::M_ERROR) ==
            errors_before)
          {
            guided = ret;
          }
        }
        catch(...)
        {
        }

        // the conversions of the arguments to the guide's parameters
        if(guided.has_value() && guided->id() == ID_struct_tag)
        {
          std::vector<std::pair<unsigned, unsigned>> conversions;
          try
          {
            sfinae_contextt sfinae_guard{*this};
            for(std::size_t i = 0; i < arg_types.size(); ++i)
            {
              typet parameter_type =
                i < pattern_types.size()
                  ? pattern_types[i]
                  : pack_elements[i - pattern_types.size()];
              typecheck_type(parameter_type);
              unsigned rank = 0;
              unsigned cv_distance = 0;
              exprt converted;
              if(!implicit_conversion_sequence(
                   typed_args[i],
                   parameter_type,
                   converted,
                   rank,
                   &cv_distance))
              {
                break;
              }
              conversions.emplace_back(rank, cv_distance);
            }
          }
          catch(...)
          {
          }
          if(conversions.size() == arg_types.size())
          {
            viable_guides.push_back(
              {*guided, &guide, gid->identifier, std::move(conversions)});
          }
        }
      }
    }

    if(
      guided.has_value() && guided->id() == ID_struct_tag &&
      !first_deduced_guide.has_value())
    {
      first_deduced_guide = guided;
    }
  }

  if(!viable_guides.empty())
  {
    // whether candidate a is better than candidate b
    const auto better =
      [this](const guide_candidatet &a, const guide_candidatet &b)
    {
      bool some_better = false;
      for(std::size_t i = 0; i < a.conversions.size(); ++i)
      {
        if(a.conversions[i] > b.conversions[i])
          return false;
        if(a.conversions[i] < b.conversions[i])
          some_better = true;
      }
      if(some_better)
        return true;
      return function_template_at_least_as_specialised(
               *a.guide, *b.guide, a.identifier, b.identifier) &&
             !function_template_at_least_as_specialised(
               *b.guide, *a.guide, b.identifier, a.identifier);
    };
    for(const auto &candidate : viable_guides)
    {
      if(std::all_of(
           viable_guides.begin(),
           viable_guides.end(),
           [&](const guide_candidatet &other)
           { return &other == &candidate || better(candidate, other); }))
      {
        return candidate.guided;
      }
    }
  }
  if(first_deduced_guide.has_value())
    return first_deduced_guide;

  // [over.match.class.deduct]/1 copy deduction candidate: when the
  // initializer is a single object whose type is (a reference to, possibly
  // cv-qualified) a specialization of this same class template, deduction
  // selects that very specialization -- `Box c{b}` with `b` of type
  // `Box<int>` is `Box<int>`, not `Box<Box<int>>`.
  if(arg_types.size() == 1)
  {
    typet at = arg_types.front();
    if(is_reference(at))
      at = to_reference_type(at).base_type();
    if(at.id() == ID_struct_tag)
    {
      const symbolt &arg_class = lookup(to_struct_tag_type(at));
      if(arg_class.base_name == class_template_name.get_base_name())
      {
        at.remove(ID_C_constant);
        return at;
      }
    }
  }

  // Implicit deduction guides synthesised from the primary template's
  // constructors ([over.match.class.deduct]/1.1, [temp.deduct.guide]): a
  // constructor C(P0, P1, ...) yields a guide that deduces the class template
  // parameters by matching the constructor parameter *patterns* against the
  // arguments.  This is needed whenever a constructor parameter is not exactly
  // a template parameter -- e.g. `Wrap(T *p)` must deduce `Wrap<int>` from an
  // `int *` argument, where the positional fallback would wrongly pick
  // `Wrap<int *>`.
  // the deduced template arguments: types (ID_type) and, for a non-type
  // parameter, its value
  exprt::operandst deduced_types;
  bool skipped_explicit_constructor = false;
  {
    const symbolt *csym = symbol_table.lookup(template_id->identifier);
    auto scope_it = cpp_scopes.id_map.find(template_id->identifier);
    if(
      csym != nullptr && csym->type.id() == ID_cpp_declaration &&
      csym->type.get_bool(ID_is_template) &&
      scope_it != cpp_scopes.id_map.end() && scope_it->second != nullptr)
    {
      const cpp_declarationt &class_decl = to_cpp_declaration(csym->type);
      // N5008 [over.match.class.deduct]/2, [over.match.list]/1: for a
      // braced-init-list, the guides from initializer-list constructors
      // are tried first, with the list as their single argument -- `std::
      // vector v{1, 2, 3}' is vector<int> through vector(initializer_list<
      // value_type>, const allocator_type & = allocator_type()); then, if
      // none is viable, all guides with the elements as the arguments.
      // An initializer-list constructor's guide deduces the list's element
      // type from each element (as an initializer_list<P> parameter does
      // from a braced list, [temp.deduct.call]/1).
      for(int phase = ctad_initializer_list_phase ? 0 : 1;
          phase < (ctad_initializer_list_phase ? 1 : 2);
          ++phase)
        for(const auto &mem : class_decl.type().find(ID_body).get_sub())
        {
          if(!deduced_types.empty())
            break;
          if(mem.id() != ID_cpp_declaration)
            continue;
          const cpp_declarationt &mdecl =
            to_cpp_declaration(static_cast<const exprt &>(mem));
          if(mdecl.type().id() != ID_constructor || mdecl.declarators().empty())
            continue;
          // N5008 [over.match.class.deduct]/5: the notional constructor keeps
          // the explicit-specifier; [over.match.copy]/1.1: in
          // copy-initialization only converting constructors are candidates
          if(copy_initialization && mdecl.member_spec().is_explicit())
          {
            skipped_explicit_constructor = true;
            continue;
          }

          // Constructor parameter patterns (in terms of the class parameters).
          std::vector<typet> patterns;
          // parameters from the first one with a default argument on
          std::size_t first_defaulted = 0;
          for(const auto &p :
              mdecl.declarators().front().type().find(ID_parameters).get_sub())
          {
            if(p.id() != ID_cpp_declaration)
              continue;
            const cpp_declarationt &pdecl =
              to_cpp_declaration(static_cast<const exprt &>(p));
            patterns.push_back(
              pdecl.declarators().empty()
                ? pdecl.type()
                : pdecl.declarators().front().merge_type(pdecl.type()));
            const bool defaulted =
              !pdecl.declarators().empty() &&
              pdecl.declarators().front().value().is_not_nil();
            if(!defaulted)
              first_defaulted = patterns.size();
          }
          // N5008 [over.match.viable]/2.3: a candidate with more parameters
          // than arguments is viable if each further parameter has a default
          // argument; those parameters take no part in deduction
          // the element type P of an initializer_list<P> (or a reference to
          // one) as the first parameter
          const auto initializer_list_element =
            [](const typet &pattern) -> std::optional<typet>
          {
            const typet *t = &pattern;
            if(
              t->id() == ID_frontend_pointer &&
              (t->get_bool(ID_C_reference) ||
               t->get_bool(ID_C_rvalue_reference)))
            {
              t = &to_type_with_subtype(*t).subtype();
            }
            if(t->id() == ID_merged_type)
            {
              for(const auto &sub : to_type_with_subtypes(*t).subtypes())
              {
                if(sub.id() == ID_cpp_name)
                  t = &sub;
              }
            }
            if(t->id() != ID_cpp_name)
              return {};
            const auto &parts = to_cpp_name(*t).get_sub();
            for(std::size_t i = 0; i + 1 < parts.size(); ++i)
            {
              if(
                parts[i].id() == ID_name &&
                parts[i].get(ID_identifier) == "initializer_list" &&
                parts[i + 1].id() == ID_template_args)
              {
                const auto &arguments =
                  to_cpp_template_args_non_tc(parts[i + 1]).arguments();
                if(arguments.size() != 1)
                  return {};
                const exprt &arg = arguments.front();
                // a type argument, possibly not yet told apart from an
                // expression (`ambiguous')
                if(arg.id() == ID_type || arg.id() == ID_ambiguous)
                  return arg.type();
                return {};
              }
            }
            return {};
          };
          if(phase == 0)
          {
            // only an initializer-list constructor, whose other parameters
            // have defaults ([dcl.init.list]/2), with the list
            if(patterns.empty() || first_defaulted > 1)
              continue;
            auto element = initializer_list_element(patterns.front());
            if(!element.has_value())
              continue;
            // a member typedef of the class (`initializer_list<value_type>'
            // with `typedef _Tp value_type;') denotes its type in the guide,
            // which is formed in the scope of the class template
            if(
              element->id() == ID_cpp_name &&
              to_cpp_name(*element).get_sub().size() == 1)
            {
              const irep_idt member_name =
                to_cpp_name(*element).get_sub().front().get(ID_identifier);
              for(const auto &other : class_decl.type().find(ID_body).get_sub())
              {
                if(other.id() != ID_cpp_declaration)
                  continue;
                const cpp_declarationt &odecl =
                  to_cpp_declaration(static_cast<const exprt &>(other));
                if(!odecl.is_typedef() || odecl.declarators().size() != 1)
                  continue;
                const cpp_declaratort &od = odecl.declarators().front();
                if(
                  od.name().get_sub().size() == 1 &&
                  od.name().get_sub().front().get(ID_identifier) == member_name)
                {
                  element = od.merge_type(odecl.type());
                  break;
                }
              }
            }
            patterns.assign(arg_types.size(), *element);
          }
          else if(
            patterns.empty() || patterns.size() < arg_types.size() ||
            first_defaulted > arg_types.size())
          {
            continue;
          }
          patterns.resize(arg_types.size());

          cpp_save_scopet save_scope(cpp_scopes);
          cpp_saved_template_mapt saved_map(template_map);
          cpp_scopes.go_to(*scope_it->second);
          template_map.build_unassigned(class_decl.template_type());
          bind_prebound(class_decl.template_type());

          cpp_typecheck_resolvet resolver(*this);
          bool deduced_ok = true;
          try
          {
            for(std::size_t i = 0; i < patterns.size(); ++i)
            {
              // N5008 [temp.deduct.call]/3: a forwarding reference is an
              // rvalue reference to a cv-unqualified template parameter "that
              // does not represent a template parameter of a class template
              // (during class template argument deduction)" -- so for a
              // constructor-derived guide, `C(_Range&&)` deduces `_Range =
              // int[5]` (not `int(&)[5]`) from an array lvalue
              // (`owning_view{declval<int(&)[5]>()}`; the class's
              // `_Range _M_r = _Range();` is ill-formed for a reference).
              // [temp.deduct.call]/3: "If P is a reference type, the type
              // referred to by P is used for type deduction" -- `S(W<T> &)'
              // deduces T from an lvalue W<int>.  (A reference to a bare
              // template parameter, `T &' / `T &&', is matched as written.)
              const typet &pattern = patterns[i];
              if(fixed_by_prebound(pattern, class_decl.template_type()))
                continue;
              const auto is_plain_name = [](const typet &t)
              {
                return t.id() == ID_cpp_name &&
                       !to_cpp_name(t).has_template_args() &&
                       !to_cpp_name(t).is_qualified();
              };
              const bool reference_to_template_id =
                pattern.id() == ID_frontend_pointer &&
                (pattern.get_bool(ID_C_reference) ||
                 pattern.get_bool(ID_C_rvalue_reference)) &&
                !is_plain_name(to_type_with_subtype(pattern).subtype());
              if(reference_to_template_id)
              {
                typet argument = arg_types[i];
                if(is_reference(argument) || is_rvalue_reference(argument))
                  argument = to_reference_type(argument).base_type();
                resolver.guess_template_args(
                  to_type_with_subtype(pattern).subtype(), argument);
                continue;
              }
              resolver.guess_template_args(
                patterns[i],
                adjust_deduction_arg(patterns[i], arg_types[i], false));
            }
          }
          catch(...)
          {
            deduced_ok = false;
          }

          if(deduced_ok)
          {
            const cpp_template_args_tct ta =
              template_map.build_template_args(class_decl.template_type());
            // N5008 [over.match.class.deduct]/1, [temp.deduct.general]/5: a
            // trailing template parameter not deduced from the guide takes its
            // default argument (`template <class C, class D = C> struct view
            // { C *p; }': view{s} is view<const char>); pass the deduced prefix
            // and let the class template supply the rest
            const auto &tparams =
              class_decl.template_type().template_parameters();
            exprt::operandst dt;
            bool usable = true;
            for(std::size_t i = 0; i < ta.arguments().size(); ++i)
            {
              const exprt &a = ta.arguments()[i];
              cpp_template_args_tct one;
              one.arguments().push_back(a);
              if(one.has_unassigned())
              {
                for(std::size_t j = i; j < tparams.size(); ++j)
                  if(!tparams[j].has_default_argument())
                    usable = false;
                break;
              }
              // a non-type parameter's argument is a constant
              if(a.id() != ID_type && !a.is_constant())
              {
                usable = false;
                break;
              }
              dt.push_back(a);
            }
            if(usable && !dt.empty())
              deduced_types = std::move(dt);
          }
        }
    }
  }

  // only the initializer-list constructors' guides in that phase
  if(ctad_initializer_list_phase && deduced_types.empty())
    return {};

  // Aggregate deduction candidate (N5008 [over.match.class.deduct]/1,
  // C++20): if the class has no constructors of its own, a hypothetical
  // guide is formed whose parameter types are the AGGREGATE ELEMENT
  // types; template arguments are deduced from the initializer per
  // [temp.deduct.call].  Deduce through the data members' declared
  // types, so a member of dependent-alias type (`range_difference_t<
  // _View>`, a non-deduced context) constrains nothing while the
  // plain `_View` member deduces with the /2 adjustments below (libc++
  // take_view's CTAD from `(__range, __n)`).
  if(deduced_types.empty())
  {
    const symbolt *csym = symbol_table.lookup(template_id->identifier);
    auto scope_it = cpp_scopes.id_map.find(template_id->identifier);
    if(
      csym != nullptr && csym->type.id() == ID_cpp_declaration &&
      csym->type.get_bool(ID_is_template) &&
      scope_it != cpp_scopes.id_map.end() && scope_it->second != nullptr)
    {
      const cpp_declarationt &class_decl = to_cpp_declaration(csym->type);
      bool has_ctor = false;
      std::vector<typet> member_patterns;
      for(const auto &mem : class_decl.type().find(ID_body).get_sub())
      {
        if(mem.id() != ID_cpp_declaration)
          continue;
        const cpp_declarationt &mdecl =
          to_cpp_declaration(static_cast<const exprt &>(mem));
        if(mdecl.type().id() == ID_constructor)
        {
          has_ctor = true;
          break;
        }
        if(mdecl.get_bool(ID_is_template) || mdecl.is_typedef())
          continue;
        if(mdecl.storage_spec().is_static())
          continue;
        for(const auto &d : mdecl.declarators())
        {
          if(d.type().id() == ID_function_type)
            continue; // member function, not an element
          member_patterns.push_back(d.merge_type(mdecl.type()));
        }
      }
      if(
        !has_ctor && !member_patterns.empty() &&
        arg_types.size() <= member_patterns.size())
      {
        // N5008 [temp.deduct.call]/2: for deduction against a by-value
        // parameter, an array argument decays to a pointer, a function
        // to a function pointer, and top-level cv-qualification is
        // dropped.
        std::vector<typet> adjusted_args = arg_types;
        for(auto &at : adjusted_args)
        {
          if(is_reference(at))
            at = to_reference_type(at).base_type();
          if(at.id() == ID_array)
            at = pointer_type(to_array_type(at).element_type());
          else if(at.id() == ID_code)
            at = pointer_type(at);
          at.remove(ID_C_constant);
        }
        cpp_save_scopet save_scope(cpp_scopes);
        cpp_saved_template_mapt saved_map(template_map);
        cpp_scopes.go_to(*scope_it->second);
        template_map.build_unassigned(class_decl.template_type());
        bind_prebound(class_decl.template_type());
        cpp_typecheck_resolvet resolver(*this);
        bool deduced_ok = true;
        try
        {
          for(std::size_t i = 0; i < adjusted_args.size(); ++i)
          {
            if(!fixed_by_prebound(
                 member_patterns[i], class_decl.template_type()))
            {
              resolver.guess_template_args(
                member_patterns[i], adjusted_args[i]);
            }
          }
        }
        catch(...)
        {
          deduced_ok = false;
        }
        if(deduced_ok)
        {
          const cpp_template_args_tct ta =
            template_map.build_template_args(class_decl.template_type());
          // N5008 [over.match.class.deduct]/1, [temp.deduct.general]/5: a
          // trailing template parameter not deduced from the guide takes its
          // default argument (`template <class C, class D = C> struct view
          // { C *p; }': view{s} is view<const char>); pass the deduced prefix
          // and let the class template supply the rest
          const auto &tparams =
            class_decl.template_type().template_parameters();
          exprt::operandst dt;
          bool usable = true;
          for(std::size_t i = 0; i < ta.arguments().size(); ++i)
          {
            const exprt &a = ta.arguments()[i];
            cpp_template_args_tct one;
            one.arguments().push_back(a);
            if(one.has_unassigned())
            {
              for(std::size_t j = i; j < tparams.size(); ++j)
                if(!tparams[j].has_default_argument())
                  usable = false;
              break;
            }
            // a non-type parameter's argument is a constant
            if(a.id() != ID_type && !a.is_constant())
            {
              usable = false;
              break;
            }
            dt.push_back(a);
          }
          if(usable && !dt.empty())
            deduced_types = std::move(dt);
        }
      }
    }
  }

  // Positional fallback ([over.match.class.deduct], simplified) when no
  // constructor-pattern guide deduced the arguments:
  //  * a trailing parameter pack absorbs the remaining arguments, so the flat
  //    template-argument list is simply every argument type
  //    (`C<...Ts>{a, b}` -> `C<decltype(a), decltype(b)>`);
  //  * otherwise each type parameter takes one argument positionally
  //    (`Pair<A, B>{a, b}` -> `Pair<decltype(a), decltype(b)>`); a single
  //    parameter shared by several aggregate members (`Agg<T>{x, y}`) is fixed
  //    by the first argument, the rest being members of that same type.
  // No viable notional constructor: only explicit ones would have deduced
  // ([over.match.class.deduct]/5: the deduction fails; the positional
  // fallback below would stand in for the excluded explicit constructor)
  if(deduced_types.empty() && skipped_explicit_constructor)
    return {};

  // (no positional guesses for the guides of an alias template: its fixed
  // arguments would not take part)
  if(deduced_types.empty() && !prebound.empty())
    return {};

  if(deduced_types.empty())
  {
    const auto type_argument = [](const typet &type)
    {
      exprt type_arg(ID_type);
      type_arg.type() = type;
      return type_arg;
    };
    if(has_pack)
    {
      for(const auto &t : arg_types)
        deduced_types.push_back(type_argument(t));
    }
    else
    {
      for(std::size_t i = 0; i < n_type_params && i < arg_types.size(); ++i)
        deduced_types.push_back(type_argument(arg_types[i]));
    }
  }

  irept template_args(ID_template_args);
  irept &args_sub = template_args.add(ID_arguments);
  for(const auto &a : deduced_types)
    args_sub.get_sub().push_back(a);

  cpp_namet new_name = class_template_name;
  new_name.get_sub().push_back(template_args);
  typet result = static_cast<typet &>(static_cast<irept &>(new_name));
  typecheck_type(result);
  return result;
}

/// N5008 [dcl.fct]/20: a function declaration with a placeholder (`auto`)
/// parameter type is an abbreviated function template; each such parameter
/// introduces an invented template type parameter.  Applied to namespace-
/// scope declarations and to member declarations (a constructor
/// `subrange(auto __first, _Sent __last)` in libstdc++'s ranges header).
void cpp_typecheckt::make_abbreviated_function_template(
  cpp_declarationt &declaration)
{
  if(!declaration.is_template())
  {
    for(auto &d : declaration.declarators())
    {
      irept &func_type = d.type();
      if(func_type.id() != ID_function_type)
        continue;

      irept &params = func_type.add(ID_parameters);
      unsigned auto_count = 0;

      for(auto &p : params.get_sub())
      {
        irept &param_type = p.add(ID_type);
        if(param_type.id() == ID_auto)
          ++auto_count;
      }

      if(auto_count == 0)
        continue;

      // Synthesize template type parameters
      template_typet tmpl;
      auto &tparams = tmpl.template_parameters();
      unsigned idx = 0;

      for(auto &p : params.get_sub())
      {
        irept &param_type = p.add(ID_type);
        if(param_type.id() != ID_auto)
          continue;

        std::string name = "_auto_T" + std::to_string(idx++);
        source_locationt loc =
          static_cast<const exprt &>(param_type).source_location();

        // Create template parameter declaration
        cpp_declarationt tparam_decl;
        tparam_decl.type() = typet("cpp-template-type");
        tparam_decl.set(ID_is_type, true);
        cpp_declaratort tparam_declarator;
        tparam_declarator.name() = cpp_namet(name, loc);
        tparam_decl.add_to_operands(std::move(tparam_declarator));
        tparams.push_back(static_cast<const template_parametert &>(
          static_cast<const exprt &>(tparam_decl)));

        // Replace auto with the synthesized type name
        cpp_namet type_name(name, loc);
        param_type =
          static_cast<const typet &>(static_cast<const irept &>(type_name));
      }

      declaration.set(ID_is_template, true);
      declaration.add(ID_template_type) = std::move(tmpl);
      break;
    }
  }
}

void cpp_typecheckt::convert(cpp_declarationt &declaration)
{
  // see if the declaration is empty
  if(declaration.is_empty())
    return;

  if(explicit_specialization_converted_early(declaration))
    return;

  make_abbreviated_function_template(declaration);

  // see note_source_order
  struct source_order_scopet
  {
    std::vector<std::size_t> &stack;
    explicit source_order_scopet(
      std::vector<std::size_t> &_stack,
      std::size_t order)
      : stack(_stack)
    {
      stack.push_back(order);
    }
    ~source_order_scopet()
    {
      stack.pop_back();
    }
  } source_order_scope{
    declaration_source_order, declaration.get_size_t(ID_C_source_order)};

  // The function bodies must not be checked here,
  // but only at the very end when all declarations have been
  // processed (or considering forward declarations at least)

  // templates are done in a dedicated function
  if(declaration.is_template())
    convert_template_declaration(declaration);
  else if(
    declaration.get_bool("#explicit_instantiation") &&
    convert_explicit_instantiation(declaration))
  {
    // done
  }
  else
    convert_non_template_declaration(declaration);
}

/// N5008 [temp.explicit]: `template renamedt<ssa_exprt, L0>
/// goto_symex_statet::rename_ssa<L0>(ssa_exprt, const namespacet &);` (an
/// explicit instantiation of a function template, possibly a member
/// template named with a qualifier) instantiates the template for the given
/// -- or, without a template-argument-list, deduced -- arguments.  Treated
/// as a plain declaration it re-declared the member with a template-id
/// name ("found no match for symbol 'L0'", "already declared with different
/// type").  Instantiate it like an explicit specialization without a body;
/// anything else (an explicit class instantiation `template class X<int>;`,
/// a function without template arguments) keeps the previous handling.
/// \return true when the declaration has been handled
bool cpp_typecheckt::convert_explicit_instantiation(
  cpp_declarationt &declaration)
{
  if(declaration.declarators().size() != 1)
    return false;
  cpp_declaratort &declarator = declaration.declarators().front();
  if(declarator.type().id() != ID_function_type)
    return false;

  cpp_save_scopet saved_scope(cpp_scopes);
  cpp_namet &cpp_name = declarator.name();

  if(!cpp_name.has_template_args())
  {
    // `template long twice(long);' -- the arguments are deduced from the
    // function type ([temp.explicit]/4, [temp.deduct.decl]).  Nothing needs
    // declaring: the specialization is instantiated on use exactly as an
    // implicit instantiation would be.  Declared as written, it introduced
    // a bodiless NON-template `twice(long)' that hid the template.
    irep_idt bn;
    cpp_template_args_non_tct dummy_args;
    cpp_typecheck_resolvet resolver(*this);
    cpp_scopet &target_scope = resolver.resolve_scope(cpp_name, bn, dummy_args);
    const auto templates = target_scope.lookup(
      bn, cpp_scopet::RECURSIVE, cpp_idt::id_classt::TEMPLATE);
    return !templates.empty();
  }

  irep_idt base_name;
  cpp_template_args_non_tct template_args_non_tc;
  cpp_scopest::id_sett id_set;
  if(cpp_name.get_sub().size() == 2 && cpp_name.get_sub()[0].id() == ID_name)
  {
    base_name = cpp_name.get_sub()[0].get(ID_identifier);
    template_args_non_tc = to_cpp_template_args_non_tc(cpp_name.get_sub()[1]);
    id_set = cpp_scopes.current_scope().lookup(
      base_name, cpp_scopet::RECURSIVE, cpp_idt::id_classt::TEMPLATE);
  }
  else
  {
    cpp_typecheck_resolvet resolver(*this);
    cpp_scopet &target_scope =
      resolver.resolve_scope(cpp_name, base_name, template_args_non_tc);
    id_set = target_scope.lookup(
      base_name, cpp_scopet::SCOPE_ONLY, cpp_idt::id_classt::TEMPLATE);
    cpp_scopes.go_to(target_scope);
  }

  // drop specializations of the template from the candidate set
  for(auto it = id_set.begin(); it != id_set.end();)
  {
    auto next = std::next(it);
    if(lookup((*it)->identifier).type.find(ID_specialization_of).is_not_nil())
      id_set.erase(it);
    it = next;
  }
  // `template int box<char>::put(long);' -- a member function template of
  // a class template specialization, its own template arguments deduced
  // from the function type ([temp.explicit]/4, [temp.deduct.decl]): as
  // above, the specialization is instantiated on use.  Declared as written,
  // a bodiless non-template `put(long)' hid the member template.
  if(template_args_non_tc.is_nil())
    return !id_set.empty();

  // Several member templates of that name (overloads, e.g. rename(exprt,
  // ns) and rename(typet &, id, ns)): N5008 [temp.deduct.decl]/1 selects the
  // one whose declaration matches the explicit instantiation's declarator.
  // Approximate by the number of function parameters; if that does not
  // single one out, accept the declaration without instantiating anything
  // (instantiation happens on use), as for an explicit instantiation
  // without template arguments above.  Bailing out here sent the
  // declaration down the ordinary path, which could not resolve the
  // template argument `L1' of `template renamedt<exprt, L1>
  // goto_symex_statet::rename<L1>(exprt, const namespacet &);'.
  if(id_set.size() > 1)
  {
    const std::size_t n_params =
      declarator.type().find(ID_parameters).get_sub().size();
    for(auto it = id_set.begin(); it != id_set.end();)
    {
      auto next = std::next(it);
      const typet &t = lookup((*it)->identifier).type;
      bool keep = false;
      if(t.id() == ID_cpp_declaration)
      {
        const cpp_declarationt &decl = to_cpp_declaration(t);
        if(decl.declarators().size() == 1)
        {
          const typet &ft = decl.declarators().front().type();
          keep = ft.id() == ID_function_type &&
                 ft.find(ID_parameters).get_sub().size() == n_params;
        }
      }
      if(!keep)
        id_set.erase(it);
      it = next;
    }
    if(id_set.size() != 1)
      return true;
  }

  const symbolt &template_symbol = lookup((*id_set.begin())->identifier);
  cpp_template_args_tct template_args = typecheck_template_args(
    declaration.source_location(), template_symbol, template_args_non_tc);
  instantiate_template(
    cpp_name.source_location(), template_symbol, template_args, template_args);
  return true;
}

codet cpp_typecheckt::convert_anonymous_union(cpp_declarationt &declaration)
{
  codet new_code(ID_decl_block);
  new_code.reserve_operands(declaration.declarators().size());

  // unnamed object
  std::string identifier="#anon_union"+std::to_string(anon_counter++);

  const cpp_namet cpp_name(identifier, declaration.source_location());
  cpp_declaratort declarator;
  declarator.name()=cpp_name;

  cpp_declarator_convertert cpp_declarator_converter(*this);

  const symbolt &symbol=
    cpp_declarator_converter.convert(declaration, declarator);

  if(!cpp_is_pod(declaration.type()))
  {
    const typet &followed =
      declaration.type().id() == ID_struct_tag
        ? static_cast<const typet &>(
            follow_tag(to_struct_tag_type(declaration.type())))
      : declaration.type().id() == ID_union_tag
        ? static_cast<const typet &>(
            follow_tag(to_union_tag_type(declaration.type())))
      : declaration.type().id() == ID_c_enum_tag
        ? static_cast<const typet &>(
            follow_tag(to_c_enum_tag_type(declaration.type())))
        : declaration.type();
    error().source_location = followed.source_location();
    error() << "anonymous union is not POD" << eom;
    throw 0;
  }

  new_code.add_to_operands(code_frontend_declt(cpp_symbol_expr(symbol)));

  // do scoping
  symbolt &union_symbol = symbol_table.get_writeable_ref(
    follow_tag(to_union_tag_type(symbol.type)).get(ID_name));

  for(const auto &c : to_union_type(union_symbol.type).components())
  {
    if(c.type().id() == ID_code)
    {
      error().source_location=union_symbol.type.source_location();
      error() << "anonymous union '" << union_symbol.base_name
              << "' shall not have function members" << eom;
      throw 0;
    }

    const irep_idt &base_name = c.get_base_name();

    if(cpp_scopes.current_scope().contains(base_name))
    {
      error().source_location=union_symbol.type.source_location();
      error() << "identifier '" << base_name << "' already in scope" << eom;
      throw 0;
    }

    cpp_idt &id=cpp_scopes.current_scope().insert(base_name);
    id.id_class = cpp_idt::id_classt::SYMBOL;
    id.identifier = c.get_name();
    id.class_identifier=union_symbol.name;
    id.is_member=true;
  }

  union_symbol.type.set(ID_C_unnamed_object, symbol.base_name);

  return new_code;
}

bool cpp_typecheckt::declarators_require_complete_type(
  const cpp_declarationt &declaration)
{
  if(declaration.declarators().empty())
    return true;
  for(const auto &d : declaration.declarators())
  {
    // a function declaration, not a definition ([dcl.fct.def.general]/2)
    if(d.type().id() == ID_function_type)
    {
      if(d.value().is_not_nil() || d.find(ID_member_initializers).is_not_nil())
        return true;
      continue;
    }
    // `*p', `&r', `**pp': [basic.compound]/3, [dcl.ref]/1 -- not a pointer
    // to an array or function, nor a pointer to member
    const typet *t = &d.type();
    if(t->id() != ID_frontend_pointer && t->id() != ID_pointer)
      return true;
    while(t->id() == ID_frontend_pointer || t->id() == ID_pointer)
    {
      if(t->find(ID_to_member).is_not_nil() || t->get_sub().size() != 1)
        return true;
      t = &static_cast<const typet &>(t->get_sub().front());
    }
    if(t->is_not_nil())
      return true;
  }
  return false;
}

void cpp_typecheckt::convert_non_template_declaration(
  cpp_declarationt &declaration)
{
  PRECONDITION(!declaration.is_template());

  // we first check if this is a typedef
  typet &declaration_type=declaration.type();
  bool is_typedef=declaration.is_typedef();

  // the name anonymous tag types
  declaration.name_anon_struct_union();

  // do the type of the declaration
  // For out-of-class member definitions with trailing return types
  // (e.g., auto S::f() -> iterator), the return type name must be
  // resolved in the class scope. Defer type resolution when the
  // declaration type is an unresolved name and a declarator is qualified.
  bool defer_type = false;
  if(!declaration.declarators().empty() && declaration_type.id() == ID_cpp_name)
  {
    for(const auto &d : declaration.declarators())
    {
      if(to_cpp_name(d.name()).is_qualified())
      {
        defer_type = true;
        break;
      }
    }
  }

  if(
    !defer_type &&
    (declaration.declarators().empty() || !has_auto(declaration_type)))
  {
    // C++11 trailing return type with decltype referencing parameters:
    // put function parameters temporarily into scope so decltype can
    // resolve them.
    bool handled = false;
    if(
      declaration_type.id() == ID_decltype &&
      !declaration.declarators().empty())
    {
      const auto &d = declaration.declarators().front();
      if(d.type().id() == ID_function_type)
      {
        const irept &params = d.type().find(ID_parameters);
        if(params.get_sub().size() > 0)
        {
          cpp_save_scopet save_scope(cpp_scopes);
          // N5008 [basic.scope.param]/1.1: the parameters are in scope in the
          // trailing return type -- but only for ITS typecheck.  This
          // conversion may run at NAMESPACE scope (the deduction-time
          // skeleton instantiation under
          // guess_function_template_args); registering the temporary
          // parameter ids directly into the current scope leaked
          // `std::__args`-style entries that survive the save_scope
          // guard (it restores the current-scope POINTER only).  A
          // later lookup of the parameter from the function template's
          // own scope then sees both the leaked entry and the real
          // parameter ("symbol '__args' does not uniquely resolve" --
          // the libc++ __bind_back declaration+definition pair, the
          // last layer of the range-pipe '<<type:auto>>' failure).
          // Quarantine the temporaries in a fresh block scope: name
          // lookup never descends into child scopes, so once
          // save_scope restores the parent, the block and its ids are
          // unreachable.
          cpp_scopes.new_block_scope();
          for(const auto &p : params.get_sub())
          {
            const cpp_declarationt &pdecl =
              static_cast<const cpp_declarationt &>(p);
            if(pdecl.declarators().empty())
              continue;
            // N5008 [dcl.meaning.general]/5: the decl-specifier type
            // modified by the declarator (`X *p' declares a pointer)
            typet ptype = pdecl.declarators().front().merge_type(pdecl.type());
            typecheck_type(ptype);
            // Guard against malformed parameter declarators that
            // reach this path through template instantiation
            // (e.g., variadic pack expansions where the pack has
            // no declarator-name sub-elements yet).  Without this
            // guard, the `.front()` below dereferences a null
            // pointer and crashes with SIGSEGV.
            const auto &name_sub = pdecl.declarators().front().name().get_sub();
            if(name_sub.empty())
              continue;
            const irep_idt &pname = name_sub.front().get(ID_identifier);
            if(pname.empty())
              continue;
            const std::string sym_name =
              id2string(cpp_scopes.current_scope().prefix) + id2string(pname);
            auxiliary_symbolt psym;
            psym.name = sym_name;
            psym.base_name = pname;
            psym.type = ptype;
            psym.mode = ID_cpp;
            psym.is_parameter = true;
            if(
              symbol_table.symbols.find(sym_name) == symbol_table.symbols.end())
              symbol_table.insert(std::move(psym));
            else
            {
              // A temporary parameter symbol of this name persists from
              // an earlier instantiation of the same template scope (the
              // symbol-table entry is not removed when the scope is
              // restored).  Refresh its type with the parameter type as
              // resolved under the current template arguments, so the
              // trailing-return decltype is deduced against THIS
              // instantiation's parameters (e.g. const T vs T, which
              // select different cv-qualified member overloads).
              symbol_table.get_writeable_ref(sym_name).type = ptype;
            }
            const symbolt &inserted = symbol_table.lookup_ref(sym_name);
            cpp_idt &id = cpp_scopes.put_into_scope(inserted);
            id.id_class = cpp_idt::id_classt::SYMBOL;
          }
          typecheck_type(declaration_type);
          handled = true;
        }
      }
    }

    if(!handled)
    {
      // For typedefs, skip elaborate_class_template inside the resolver.
      // Elaboration of typedef'd template instances is deferred to usage,
      // as indicated by the !is_typedef check below.
      if(is_typedef)
      {
        // Save and RESTORE the flag rather than clearing it: this conversion
        // nests when an alias template is instantiated from another typedef
        // (`using string = basic_string<char>;` in namespace pmr resolves
        // the alias template `pmr::basic_string`, whose own declaration is
        // converted here).  Clearing the flag on the way out made the outer
        // resolver elaborate `std::basic_string<char, ..., polymorphic_
        // allocator<char>>` while polymorphic_allocator was still only
        // declared -- an instantiation N5008 [temp.inst]/2 does not permit
        // (an alias declaration does not require a complete type), which
        // left the class laid out with an incomplete member and, for user
        // code, a member never constructed.
        const bool old_skip = skip_typechecking_elaborate;
        skip_typechecking_elaborate = true;
        const bool old_alias = in_alias_declaration;
        in_alias_declaration = declaration.get_bool("#alias_declaration");
        try
        {
          typecheck_type(declaration_type);
        }
        catch(...)
        {
          in_alias_declaration = old_alias;
          skip_typechecking_elaborate = old_skip;
          throw;
        }
        in_alias_declaration = old_alias;
        skip_typechecking_elaborate = old_skip;
      }
      else
      {
        // C++17 CTAD: if the type is a class template name without
        // template arguments, try to deduce from constructor arguments.
        bool ctad_done = false;
        if(
          declaration_type.id() == ID_cpp_name &&
          !declaration.declarators().empty())
        {
          const auto &declarator = declaration.declarators().front();
          const irept &init_args = declarator.find("init_args");
          const exprt &init = declarator.value();
          std::vector<exprt> ctad_args;
          if(init_args.get_sub().size() > 0)
          {
            for(const auto &a : init_args.get_sub())
              ctad_args.push_back(static_cast<const exprt &>(a));
          }
          else if(
            init.is_not_nil() && init.id() == ID_initializer_list &&
            !init.operands().empty())
          {
            for(const auto &a : init.operands())
              ctad_args.push_back(a);
          }
          else if(init.is_not_nil())
          {
            ctad_args.push_back(init);
          }
          if(!ctad_args.empty())
          {
            if(
              auto deduced = deduce_class_template_arguments(
                to_cpp_name(static_cast<const irept &>(declaration_type)),
                ctad_args,
                false,
                init_args.get_sub().empty() && init.is_not_nil() &&
                  init.id() == ID_initializer_list))
            {
              declaration_type = *deduced;
              ctad_done = true;
            }
          }
        }
        if(!ctad_done)
        {
          // N5008 [dcl.fct.def.general]/2 + [temp.inst]/2: the return type of a
          // FUNCTION DECLARATION (no definition here) may be incomplete, so
          // naming a class template specialization there does not
          // instantiate it -- `std::set<late> make();' with `late' only
          // declared, whose eager instantiation failed on `sizeof(late)'
          // and escaped the type checker ("Unknown exception type!"); the
          // definition of make() after `late' is complete instantiates it.
          // Nor does a pointer or reference declarator (`X<int> *p').
          if(!declarators_require_complete_type(declaration))
          {
            const bool old_skip = skip_typechecking_elaborate;
            skip_typechecking_elaborate = true;
            try
            {
              typecheck_type(declaration_type);
            }
            catch(...)
            {
              skip_typechecking_elaborate = old_skip;
              throw;
            }
            skip_typechecking_elaborate = old_skip;
          }
          else
            typecheck_type(declaration_type);
        }
      }
    } // !handled
  }

  // Elaborate any class template instance _unless_ we do a typedef.
  // These are only elaborated on usage!  A function declaration's return
  // type and the type a pointer or reference declarator points to are
  // elaborated on use as well (above).
  if(!is_typedef && declarators_require_complete_type(declaration))
    elaborate_class_template(declaration_type);

  // mark as 'already typechecked'
  if(!declaration.declarators().empty() && !defer_type)
    already_typechecked_typet::make_already_typechecked(declaration_type);

  // Special treatment for anonymous unions
  if(
    declaration.declarators().empty() &&
    ((declaration.type().id() == ID_struct_tag &&
      follow_tag(to_struct_tag_type(declaration.type()))
        .get_bool(ID_C_is_anonymous)) ||
     (declaration.type().id() == ID_union_tag &&
      follow_tag(to_union_tag_type(declaration.type()))
        .get_bool(ID_C_is_anonymous)) ||
     declaration.type().get_bool(ID_C_is_anonymous)))
  {
    if(declaration.type().id() != ID_union_tag)
    {
      error().source_location = declaration.type().source_location();
      error() << "top-level declaration does not declare anything"
              << eom;
      throw 0;
    }

    convert_anonymous_union(declaration);
  }

  // do the declarators (optional)
  for(auto &d : declaration.declarators())
  {
    // N5008 [dcl.ambig.res]/1: `T D(a, b, ...)` where every `a, b` could
    // syntactically be a parameter declaration parses as a FUNCTION
    // declaration -- but the ambiguity only exists when the names CAN be
    // types; when a name does not resolve to a type, the construct is a
    // variable with a parenthesized initializer.  The parser (which has
    // no name lookup) always produced the function interpretation at
    // non-statement scope, so `void *&child(__left_);` at namespace
    // scope became a bogus function declaration whose "parameter type"
    // `__left_` later failed conversion (libc++'s __tree
    // __insert_unique node linking).  Re-interpret here, where lookup
    // is available.
    if(
      d.type().id() == ID_function_type && d.value().is_nil() && !is_typedef &&
        !d.get_is_parameter() &&
        // N5008 [dcl.fct]/1: a cv-qualifier-seq in this position belongs
        // to a (member) function declarator only; a variable cannot have
        // one, so `... do_close(catalog) const` is unambiguously a
        // function.  (Read through a CONST reference: the non-const
        // accessor add()s an empty node, which is not nil.)
        [&]() -> bool
      {
        const irept &mq =
          static_cast<const cpp_declaratort &>(d).method_qualifier();
        return mq.is_nil() || mq.id().empty();
      }())
    {
      // N5008 [basic.scope.class]/1: for a member declared OUTSIDE
      // its class (`void messages<char>::do_close(catalog);`), names
      // after the declarator-id are looked up in the member's class.
      // Resolve the qualified declarator's scope and perform the
      // can-it-be-a-type probes there; probing at namespace scope
      // missed class-scope (and inherited, [class.member.lookup])
      // typedefs like messages_base::catalog and mis-reinterpreted the
      // explicit-specialization DECLARATION as a void variable with a
      // parenthesized initializer (the libstdc++ <locale>/<regex>
      // `template <> void messages<char>::do_close(catalog) const;`
      // shape).
      cpp_save_scopet redisambig_scope_guard(cpp_scopes);
      {
        bool name_is_qualified = false;
        for(const auto &sub : d.name().get_sub())
          if(sub.id() == ID_scope_resolution)
            name_is_qualified = true;
        if(name_is_qualified)
        {
          try
          {
            cpp_typecheck_resolvet scope_resolver(*this);
            irep_idt scope_base;
            cpp_template_args_non_tct scope_targs;
            cpp_scopet &member_scope =
              scope_resolver.resolve_scope(d.name(), scope_base, scope_targs);
            cpp_scopes.go_to(member_scope);
          }
          catch(...)
          {
            // scope unresolvable: keep probing at the current scope
          }
        }
      }
      const irept::subt &params = d.type().find(ID_parameters).get_sub();
      bool all_bare_nontype_names = !params.empty();
      for(const auto &param : params)
      {
        if(param.id() != ID_cpp_declaration)
        {
          all_bare_nontype_names = false;
          break;
        }
        const cpp_declarationt &pdecl =
          static_cast<const cpp_declarationt &>(param);
        // the ambiguous shape: a bare unqualified name with an empty
        // declarator, or with the abstract declarator `()' of a function
        // without parameters, which as an expression is a call (`bool
        // b(rd());' with rd a function)
        const typet &declarator_type =
          pdecl.declarators().size() == 1
            ? pdecl.declarators().front().type()
            : static_cast<const typet &>(get_nil_irep());
        const bool is_call =
          declarator_type.id() == ID_function_type &&
          declarator_type.find(ID_parameters).get_sub().empty() &&
          to_type_with_subtype(declarator_type).subtype().is_nil();
        if(
          pdecl.type().id() != ID_cpp_name ||
          to_cpp_name(pdecl.type()).is_qualified() ||
          to_cpp_name(pdecl.type()).has_template_args() ||
          pdecl.declarators().size() != 1 ||
          pdecl.declarators().front().name().is_not_nil() ||
          (declarator_type.is_not_nil() && !is_call))
        {
          all_bare_nontype_names = false;
          break;
        }
        // does the name resolve to a TYPE?  If it can, [dcl.ambig.res]/1
        // keeps the function interpretation.
        cpp_typecheck_resolvet resolver(*this);
        const exprt as_type = resolver.resolve(
          to_cpp_name(pdecl.type()),
          cpp_typecheck_resolvet::wantt::TYPE,
          cpp_typecheck_fargst(),
          false); // no exception on failure
        if(as_type.is_not_nil() && as_type.id() == ID_type)
        {
          all_bare_nontype_names = false;
          break;
        }
      }
      if(all_bare_nontype_names)
      {
        // variable with parenthesized initializer: the initializer
        // expressions are the (mis-parsed) parameter names
        exprt init_args(ID_initializer);
        for(const auto &param : params)
        {
          const cpp_declarationt &pdecl =
            static_cast<const cpp_declarationt &>(param);
          const exprt &name = static_cast<const exprt &>(
            static_cast<const irept &>(to_cpp_name(pdecl.type())));
          if(pdecl.declarators().front().type().is_nil())
            init_args.add_to_operands(name);
          else
          {
            init_args.add_to_operands(side_effect_expr_function_callt{
              name, {}, uninitialized_typet{}, name.source_location()});
          }
        }
        typet var_type = to_type_with_subtype(d.type()).subtype();
        d.type() = var_type;
        d.init_args().swap(init_args);
      }
    }

    // copy the declarator (we destroy the original)
    cpp_declaratort declarator=d;

    cpp_declarator_convertert cpp_declarator_converter(*this);

    cpp_declarator_converter.is_typedef=is_typedef;

    symbolt &symbol=cpp_declarator_converter.convert(
      declaration_type, declaration.storage_spec(),
      declaration.member_spec(), declarator);
    note_source_order(symbol.name, declaration, d.value().id() == ID_code);

    if(!symbol.is_type && !symbol.is_extern && symbol.type.id() == ID_empty)
    {
      error().source_location = symbol.location;
      error() << "void-typed symbol not permitted" << eom;
      throw 0;
    }

    // any template instance to remember?
    if(declaration.find(ID_C_template).is_not_nil())
    {
      symbol.type.set(ID_C_template, declaration.find(ID_C_template));
      symbol.type.set(
        ID_C_template_arguments,
        declaration.find(ID_C_template_arguments));
    }

    // replace declarator by symbol expression
    exprt tmp=cpp_symbol_expr(symbol);
    d.swap(tmp);

    // is there a constructor to be called for the declarator?
    // N5008 [dcl.constexpr]/6: a constexpr object of class type whose
    // constructor call the declarator converter already evaluated has its
    // value (a struct constant, record_constexpr_object_value) -- it is the
    // object's static initializer; do not replace it by the constructor
    // call, which left `constexpr P gp(42);' at namespace scope without a
    // value, so `static_assert(gp.v == 42)' could not be evaluated (and was
    // skipped silently).
    const bool has_constexpr_value =
      declaration.storage_spec().is_constexpr() &&
      symbol.value.id() == ID_struct;
    if(
      symbol.is_lvalue && declarator.init_args().has_operands() &&
      !has_constexpr_value)
    {
      auto constructor = cpp_constructor(
        symbol.location,
        cpp_symbol_expr(symbol),
        paren_init_arguments(declarator.init_args().operands()),
        true);

      if(constructor.has_value())
        symbol.value = constructor.value();
      else
        symbol.value = nil_exprt();
    }
    else if(
      symbol.is_static_lifetime && !symbol.is_extern && symbol.value.is_nil() &&
      !declarator.init_args().has_operands())
    {
      // A namespace-scope or static-storage object with no initializer is
      // default-initialized.  Its construction is emitted later during
      // static initialization with access control disabled, so verify
      // here -- at the point of declaration, where the enclosing scope is
      // the point of use -- that the selected default constructor is
      // accessible ([dcl.init], [class.access]).  Block-scope automatic
      // variables are checked at their declaration statement instead.
      check_default_constructor_access(
        symbol.type, symbol.location, &cpp_scopes.current_scope());
    }
  }
}
