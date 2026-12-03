/*******************************************************************\

Module: C++ Language Type Checking

Author: Daniel Kroening, kroening@cs.cmu.edu

\*******************************************************************/

/// \file
/// C++ Language Type Checking

#include "cpp_typecheck.h"
#include "cpp_typecheck_fargs.h"
#include "cpp_typecheck_resolve.h"

#include <functional>
#include <optional>

#ifdef DEBUG
#  include <iostream>
#endif

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/expr_initializer.h>
#include <util/pointer_offset_size.h>
#include <util/simplify_expr.h>
#include <util/std_types.h>
#include <util/symbol_table_base.h>

#include <ansi-c/c_qualifiers.h>
#include <ansi-c/padding.h>

#include "cpp_convert_type.h"
#include "cpp_declarator_converter.h"
#include "cpp_name.h"
#include "cpp_sfinae_context.h"
#include "cpp_type2name.h"
#include "cpp_using.h"
#include "cpp_util.h"

#include <algorithm>

bool cpp_typecheckt::has_const(const typet &type)
{
  if(type.id() == ID_const)
    return true;
  else if(type.id() == ID_merged_type)
  {
    for(const typet &subtype : to_type_with_subtypes(type).subtypes())
    {
      if(has_const(subtype))
        return true;
    }

    return false;
  }
  else
    return false;
}

bool cpp_typecheckt::has_volatile(const typet &type)
{
  if(type.id() == ID_volatile)
    return true;
  else if(type.id() == ID_merged_type)
  {
    for(const typet &subtype : to_type_with_subtypes(type).subtypes())
    {
      if(has_volatile(subtype))
        return true;
    }

    return false;
  }
  else
    return false;
}

bool cpp_typecheckt::has_auto(const typet &type)
{
  if(type.id() == ID_auto)
    return true;
  else if(type.id() == ID_decltype && type.get_bool("#auto"))
    return true;
  else if(
    type.id() == ID_merged_type || type.id() == ID_frontend_pointer ||
    type.id() == ID_pointer)
  {
    for(const typet &subtype : to_type_with_subtypes(type).subtypes())
    {
      if(has_auto(subtype))
        return true;
    }

    return false;
  }
  else if(type.id() == ID_code)
  {
    return has_auto(to_code_type(type).return_type());
  }
  else
    return false;
}

cpp_scopet &cpp_typecheckt::tag_scope(
  const irep_idt &base_name,
  bool has_body,
  bool tag_only_declaration)
{
  // The scope of a compound identifier is difficult,
  // and is different from C.
  //
  // For instance:
  // class A { class B {} }   --> A::B
  // class A { class B; }     --> A::B
  // class A { class B *p; }  --> ::B
  // class B { }; class A { class B *p; } --> ::B
  // class B { }; class A { class B; class B *p; } --> A::B

  // If there is a body, or it's a tag-only declaration,
  // it's always in the current scope, even if we already have
  // it in an upwards scope.

  if(has_body || tag_only_declaration)
    return cpp_scopes.current_scope();

  // No body. Not a tag-only-declaration.
  // Check if we have it already. If so, take it.

  // we should only look for tags, but we don't
  const auto id_set =
    cpp_scopes.current_scope().lookup(base_name, cpp_scopet::RECURSIVE);

  for(const auto &id : id_set)
  {
    if(!id->is_class())
      continue;
    // N5008 [basic.lookup.elab]/1, [namespace.udecl]/1: the class found
    // may have been introduced by a using-declaration (`namespace std {
    // using ::timespec; }' in <ctime>); `struct timespec' then names that
    // class, declared in its own scope, not a new class of the scope of
    // the using-declaration
    const auto declared = cpp_scopes.id_map.find(id->identifier);
    if(declared != cpp_scopes.id_map.end() && declared->second != nullptr)
      return static_cast<cpp_scopet &>(declared->second->get_parent());
    return static_cast<cpp_scopet &>(id->get_parent());
  }

  // N5008 [dcl.type.elab]/3: a tag without body that lookup does not find,
  // and that is not a tag-only declaration, declares a class whose target
  // scope is the nearest enclosing namespace or block scope (not a class,
  // template parameter or function parameter scope).
  cpp_scopet *scope = &cpp_scopes.current_scope();
  while(!scope->is_global_scope() &&
        scope->id_class != cpp_idt::id_classt::BLOCK_SCOPE)
  {
    scope = &scope->get_parent();
  }
  return *scope;
}

bool cpp_typecheckt::defer_member_class_definition(
  const irep_idt &symbol_name,
  const typet &type,
  const cpp_scopet &dest_scope,
  bool tag_only)
{
  // `struct member { ... };' in the scope of its class: not `struct member {
  // ... } m;', whose data member requires the definition, nor an anonymous
  // struct or union, whose definition is instantiated with its class
  // (N5008 [temp.inst]/3.2)
  if(
    !tag_only || type.get_bool(ID_C_is_anonymous) ||
    type.find(ID_tag).is_nil() || &dest_scope != &cpp_scopes.current_scope() ||
    !dest_scope.is_class() || member_classes_being_completed.count(symbol_name))
  {
    return false;
  }
  const symbolt *enclosing = symbol_table.lookup(dest_scope.identifier);
  if(
    enclosing == nullptr ||
    (enclosing->type.id() != ID_struct && enclosing->type.id() != ID_union))
  {
    return false;
  }
  // [temp.inst]/3.1: the enclosing class is a class template specialization
  // (not an explicit specialization, `template <> struct X<int>', which is
  // a class whose member classes are defined, not instantiated), or a member
  // class of one ([temp.pre]/8: a templated class)
  bool templated = enclosing->type.get_bool("#templated_member_class");
  if(!templated && enclosing->type.get_bool(ID_template_class_instance))
  {
    const symbolt *class_template =
      symbol_table.lookup(enclosing->type.get(ID_identifier));
    templated = class_template != nullptr &&
                class_template->type.get_bool(ID_is_template) &&
                !to_cpp_declaration(class_template->type)
                   .template_type()
                   .template_parameters()
                   .empty();
  }
  if(!templated)
    return false;
  deferred_member_classt &record = deferred_member_classes[symbol_name];
  record.definition = type;
  record.enclosing_class = enclosing->name;
  record.template_map = template_map;
  record.instantiation_stack = instantiation_stack;
  return true;
}

void cpp_typecheckt::complete_deferred_member_class(const irep_idt &symbol_name)
{
  const auto record_it = deferred_member_classes.find(symbol_name);
  if(record_it == deferred_member_classes.end())
    return;
  const deferred_member_classt record = std::move(record_it->second);
  deferred_member_classes.erase(record_it);

  const symbolt *symbol = symbol_table.lookup(symbol_name);
  const auto scope_it = cpp_scopes.id_map.find(record.enclosing_class);
  if(
    symbol == nullptr ||
    (symbol->type.id() != ID_struct && symbol->type.id() != ID_union) ||
    !to_struct_union_type(symbol->type).is_incomplete() ||
    scope_it == cpp_scopes.id_map.end() || scope_it->second == nullptr ||
    !scope_it->second->is_scope)
  {
    return;
  }
  const typet incomplete_type = symbol->type;

  // [temp.point]/4: instantiated in the context of the enclosing
  // specialization's instantiation
  cpp_save_scopet saved_scope(cpp_scopes);
  cpp_saved_template_mapt saved_map(template_map);
  template_map = record.template_map;
  struct restore_contextt
  {
    cpp_typecheckt &typecheck;
    const irep_idt name;
    instantiation_stackt stack;
    ~restore_contextt()
    {
      typecheck.instantiation_stack.swap(stack);
      typecheck.member_classes_being_completed.erase(name);
    }
  } restore_context{*this, symbol_name, record.instantiation_stack};
  instantiation_stack.swap(restore_context.stack);
  member_classes_being_completed.insert(symbol_name);
  cpp_scopes.go_to(static_cast<cpp_scopet &>(*scope_it->second));

  typet definition = record.definition;
  // the member classes of this class are members of a templated class, too
  definition.set("#templated_member_class", true);
  try
  {
    typecheck_type(definition);
  }
  catch(...)
  {
    // a definition that cannot be instantiated leaves the class incomplete
    // (the error has been reported); do not keep a half-converted layout
    if(symbolt *writeable = symbol_table.get_writeable(symbol_name))
      writeable->type = incomplete_type;
    throw;
  }
  if(!record.tag.empty())
    symbol_table.get_writeable_ref(symbol_name).type.set(ID_tag, record.tag);
}

void cpp_typecheckt::typecheck_compound_type(struct_union_typet &type)
{
  // first save qualifiers
  c_qualifierst qualifiers(type);

  // The attributes of a class type defined in PLACE as a member type
  // (`struct { ... } __attribute__((aligned(16))) n;' under `#pragma
  // pack(4)') belong to the tag type the member gets, as the C front end
  // has it (c_typecheck_type.cpp): the `aligned' is the type's own
  // alignment (ID_C_type_alignment: ignored inside a packed struct, but it
  // sizes the type), the #pragma pack cap is that of the member's
  // placement.  Left on the class symbol alone, the member was placed at
  // the type's full alignment.
  exprt in_place_alignment =
    static_cast<const exprt &>(type.find(ID_C_alignment));
  const irept in_place_pragma_pack = type.find(ID_C_pragma_pack);

  // now clear them from the type
  type.remove(ID_C_constant);
  type.remove(ID_C_volatile);
  type.remove(ID_C_restricted);

  // get the tag name
  bool has_tag = type.find(ID_tag).is_not_nil();
  irep_idt base_name;
  cpp_scopet *dest_scope = nullptr;
  bool has_body = type.find(ID_body).is_not_nil();
  bool tag_only_declaration = type.get_bool(ID_C_tag_only_declaration);
  bool is_union = type.id() == ID_union;

  if(!has_tag)
  {
    // most of these should be named by now; see
    // cpp_declarationt::name_anon_struct_union()

    base_name = std::string("#anon_") + std::to_string(++anon_counter);
    type.set(ID_C_is_anonymous, true);
    dest_scope = &cpp_scopes.current_scope();
  }
  else
  {
    const cpp_namet &cpp_name = to_cpp_name(type.find(ID_tag));

    // scope given?
    if(cpp_name.is_simple_name())
    {
      base_name = cpp_name.get_base_name();

      // anonymous structs always go into the current scope
      if(type.get_bool(ID_C_is_anonymous))
        dest_scope = &cpp_scopes.current_scope();
      else
        dest_scope = &tag_scope(base_name, has_body, tag_only_declaration);
    }
    else
    {
      cpp_save_scopet cpp_save_scope(cpp_scopes);
      cpp_typecheck_resolvet cpp_typecheck_resolve(*this);
      cpp_template_args_non_tct t_args;
      dest_scope =
        &cpp_typecheck_resolve.resolve_scope(cpp_name, base_name, t_args);
    }
  }

  // The identifier 'tag-X' matches what the C front-end does!
  // The hyphen is deliberate to avoid collisions with other
  // identifiers.
  const irep_idt symbol_name =
    dest_scope->prefix + "tag-" + id2string(base_name) + dest_scope->suffix;

  // check if we have it already

  if(const auto maybe_symbol = symbol_table.lookup(symbol_name))
  {
    // we do!
    const symbolt &symbol = *maybe_symbol;

    if(has_body)
    {
      if(
        symbol.type.id() == type.id() &&
        to_struct_union_type(symbol.type).is_incomplete() &&
        !symbol.type.get_bool(ID_template_class_instance) &&
        defer_member_class_definition(
          symbol_name, type, *dest_scope, tag_only_declaration))
      {
        // N5008 [temp.inst]/3.1: a member class declared before its
        // definition in the class template; the definition is instantiated
        // when required (complete_deferred_member_class)
      }
      else if(
        symbol.type.id() == type.id() &&
        to_struct_union_type(symbol.type).is_incomplete())
      {
        // a previously incomplete struct/union becomes complete
        symbolt &writeable_symbol = symbol_table.get_writeable_ref(symbol_name);
        // Preserve template metadata across the type swap — the
        // incomplete type may carry ID_C_template set by
        // class_template_symbol, which the new complete type lacks.
        // Same applies to ID_template_class_instance: the incomplete
        // symbol created for a class-template instance by
        // `cpp_instantiate_template.cpp:372` carries this flag, but
        // the new complete type produced by the parser does not.
        // Without explicit preservation, downstream consumers that
        // gate on `template_class_instance` (e.g. the empty/
        // incomplete-instance retry path inside
        // `elaborate_class_template` and the un-elaborated-scope
        // recovery path in `cpp_typecheck_resolve.cpp`) see the
        // flag as false after the swap and treat partially
        // elaborated instances as fully complete user classes.
        // Concrete observed effect: members of stdlib containers
        // (`std::vector<X>::clear`, `forward_list_as_mapt::swap`,
        // `std::unordered_map<X>::iterator`, ...) accessed inside
        // a sibling template's body fail to resolve because the
        // container instance never gets re-elaborated.
        const bool saved_is_anonymous =
          writeable_symbol.type.get_bool(ID_C_is_anonymous);
        irept saved_c_template = writeable_symbol.type.find(ID_C_template);
        irept saved_c_template_arguments =
          writeable_symbol.type.find(ID_C_template_arguments);
        // Also keep the primary-template-relative argument list recorded by
        // class_template_symbol; [temp.deduct.type] deduction against this
        // instance reads it (a specialization's ID_C_template_arguments is
        // relative to the specialization's own parameter list).
        irept saved_full_template_args =
          writeable_symbol.type.find(ID_full_template_args);
        const bool saved_template_class_instance =
          writeable_symbol.type.get_bool(ID_template_class_instance);
        // The instance's link back to its primary template
        // (ID_identifier, set by instantiate_template): without it a
        // later re-elaboration of an empty/incomplete instance
        // (elaborate_class_template) cannot find the template to
        // re-instantiate from.
        const irep_idt saved_template_identifier =
          writeable_symbol.type.get(ID_identifier);
        writeable_symbol.type.swap(type);
        if(
          writeable_symbol.type.find(ID_C_template).is_nil() &&
          saved_c_template.is_not_nil())
        {
          writeable_symbol.type.set(ID_C_template, saved_c_template);
          writeable_symbol.type.set(
            ID_C_template_arguments, saved_c_template_arguments);
        }
        if(
          writeable_symbol.type.find(ID_full_template_args).is_nil() &&
          saved_full_template_args.is_not_nil())
        {
          writeable_symbol.type.set(
            ID_full_template_args, saved_full_template_args);
        }
        if(saved_template_class_instance)
          writeable_symbol.type.set(ID_template_class_instance, true);
        // Anonymity likewise survives completion (see the bodyless
        // branch below): the completing type node was named `#anon_N`
        // by the FIRST conversion, so its own flag may be absent.
        if(saved_is_anonymous)
          writeable_symbol.type.set(ID_C_is_anonymous, true);
        if(
          writeable_symbol.type.get(ID_identifier).empty() &&
          !saved_template_identifier.empty())
        {
          writeable_symbol.type.set(ID_identifier, saved_template_identifier);
        }
        // N5008 [temp.inst]/2: the members and base-specifiers of a
        // template instance are typechecked with the template's
        // parameters bound to the instance's arguments.  This
        // completion path can be reached from contexts other than
        // instantiate_template (which builds the map itself) -- e.g. a
        // re-elaboration triggered at a later point of instantiation
        // ([temp.point]) after a previously-incomplete argument type
        // was completed.  Rebuild the map from the arguments recorded
        // on the instance, exactly as add_method_body does for
        // deferred method bodies.
        cpp_saved_template_mapt saved_map_for_completion(template_map);
        if(
          writeable_symbol.type.get_bool(ID_template_class_instance) &&
          writeable_symbol.type.find(ID_C_template).is_not_nil() &&
          writeable_symbol.type.find(ID_C_template_arguments).is_not_nil())
        {
          template_map.build(
            static_cast<const template_typet &>(
              writeable_symbol.type.find(ID_C_template)),
            static_cast<const cpp_template_args_tct &>(
              writeable_symbol.type.find(ID_C_template_arguments)));
        }
        try
        {
          typecheck_compound_body(writeable_symbol);
        }
        catch(const incomplete_dependency_exceptiont &)
        {
          // N5008 [temp.inst]/2 + [temp.point]: an implicit instantiation
          // that fails because a type it depends on is not complete YET
          // (libstdc++'s `_Rb_tree_node<X>' with its `unsigned char
          // _M_storage[sizeof(X)]', reached through `std::set<X>' while X
          // is only declared) must not leave the specialization as a
          // half-built, "complete" class: put the incomplete instance back
          // so the next context that requires the complete type (after X
          // is defined) instantiates it again.
          if(saved_template_class_instance)
          {
            writeable_symbol.type.swap(type);
            erase_instance_members(writeable_symbol);
            if(
              writeable_symbol.type.find(ID_C_template).is_nil() &&
              saved_c_template.is_not_nil())
            {
              writeable_symbol.type.set(ID_C_template, saved_c_template);
              writeable_symbol.type.set(
                ID_C_template_arguments, saved_c_template_arguments);
            }
          }
          throw;
        }

        // An instance completed here (through the incomplete-to-complete
        // swap) rather than through instantiate_template -- e.g. the
        // explicitly/extern-instantiated std::__cxx11::basic_string<char> --
        // never has its deferred inline member bodies drained by
        // instantiate_template, so clean_up() would discard them and members
        // such as _S_copy_chars become no-ops.  Queue them here.  Per N5008
        // [temp.inst]/4 + Note 4 an odr-used (inline) member must be
        // implicitly instantiated, and CBMC links no library that could
        // supply the definition.  Restricted to template instances; only
        // inline (already-bodied) members are queued; idempotent.
        if(
          writeable_symbol.type.get_bool(ID_template_class_instance) &&
          writeable_symbol.type.find(ID_C_template).is_not_nil() &&
          writeable_symbol.type.find(ID_C_template_arguments).is_not_nil())
        {
          queue_deferred_methods_of_instance(writeable_symbol.name);

          // Record the instance in the owning template's
          // `instantiated_with` list, exactly as instantiate_template
          // does.  An instance completed HERE was typically created by an
          // explicit instantiation declaration ([temp.explicit], e.g.
          // libstdc++'s `extern template class basic_string<char>;`),
          // which precedes the out-of-line member definitions included
          // later (bits/basic_string.tcc at the bottom of <string>).
          // Converting such a definition replays it for every recorded
          // instance (cpp_typecheck_template.cpp); without this record
          // the members defined out of line (rfind, find, compare, ...)
          // silently stayed BODYLESS for this instance and calls to them
          // were havocked -- N5008 [temp.inst]/4 + Note 4 require them to
          // be implicitly instantiated when odr-used, and CBMC links no
          // library that could supply the definitions.
          {
            // The owning template's symbol id (`[ns::]template.Name<...>`)
            // is the scope prefix of the template parameters recorded in
            // the instance's ID_C_template.
            const auto &tmpl_type = static_cast<const template_typet &>(
              writeable_symbol.type.find(ID_C_template));
            if(!tmpl_type.template_parameters().empty())
            {
              const auto &front_param = tmpl_type.template_parameters().front();
              const std::string param_id = id2string(
                front_param.id() == ID_type
                  ? front_param.type().get(ID_identifier)
                  : front_param.get(ID_identifier));
              // Find the template symbol that declares exactly this
              // parameter: its own template_type records the identical
              // parameter identifier.  (The identifier's scope prefix is a
              // numbered template SCOPE id, not a symbol id, so it cannot
              // be looked up directly.)
              symbolt *template_symbol = nullptr;
              if(!param_id.empty())
                template_symbol = template_by_first_parameter(param_id);
              if(template_symbol != nullptr)
              {
                irept &instantiated_with =
                  template_symbol->value.add(ID_instantiated_with);
                instantiated_with.get_sub().push_back(
                  writeable_symbol.type.find(ID_C_template_arguments));
              }
            }
          }
        }
      }
      else if(symbol.type.get_bool(ID_C_is_anonymous))
      {
        // we silently ignore
      }
      else
      {
        error().source_location = type.source_location();
        error() << "compound tag '" << base_name << "' declared previously\n"
                << "location of previous definition: " << symbol.location
                << eom;
        throw 0;
      }
    }
    else if(symbol.type.id() != type.id())
    {
      error().source_location = type.source_location();
      error() << "redefinition of '" << symbol.pretty_name << "'"
              << " as different kind of tag" << eom;
      throw 0;
    }
  }
  else
  {
    // produce new symbol
    type_symbolt symbol{symbol_name, type, ID_cpp};
    symbol.base_name = base_name;
    symbol.location = type.source_location();
    symbol.module = module;
    symbol.pretty_name = cpp_scopes.current_scope().prefix +
                         id2string(symbol.base_name) +
                         cpp_scopes.current_scope().suffix;
    symbol.type.set(
      ID_tag, cpp_scopes.current_scope().prefix + id2string(symbol.base_name));

    // move early, must be visible before doing body
    symbolt *new_symbol;

    if(symbol_table.move(symbol, new_symbol))
    {
      error().source_location = symbol.location;
      error() << "cpp_typecheckt::typecheck_compound_type: "
              << "symbol_table.move() failed" << eom;
      throw 0;
    }

    // put into dest_scope
    cpp_idt &id = cpp_scopes.put_into_scope(*new_symbol, *dest_scope);

    id.id_class = cpp_idt::id_classt::CLASS;
    id.is_scope = true;
    id.prefix = cpp_scopes.current_scope().prefix +
                id2string(new_symbol->base_name) +
                cpp_scopes.current_scope().suffix + "::";
    id.class_identifier = new_symbol->name;
    id.id_class = cpp_idt::id_classt::CLASS;

    // N5008 [temp.inst]/3.1: the implicit instantiation of a class template
    // specialization instantiates the declarations, not the definitions, of
    // its member classes; a definition is instantiated where the member
    // class is required to be complete ([temp.inst]/4,
    // complete_deferred_member_class)
    const bool deferred =
      has_body && defer_member_class_definition(
                    new_symbol->name, type, *dest_scope, tag_only_declaration);

    if(deferred)
      deferred_member_classes[new_symbol->name].tag =
        new_symbol->type.get(ID_tag);

    if(has_body && !deferred)
      typecheck_compound_body(*new_symbol);
    else
    {
      struct_union_typet new_type(new_symbol->type.id());
      new_type.set(ID_tag, new_symbol->base_name);
      new_type.make_incomplete();
      new_type.add_source_location() = type.source_location();
      // An anonymous member struct/union stays anonymous while
      // incomplete: with a GNU attribute (e.g. libc++ <string>'s
      // `struct __attribute__((__packed__)) { ... };` rep bitfields)
      // the parser delivers the BODY separately, so this bodyless
      // first conversion must not lose the flag or the later
      // anonymous-member injection ([class.union.anon]/1 extended to
      // GNU anonymous structs) never fires and the members are
      // unreachable ("symbol '__cap_' is unknown").
      if(type.get_bool(ID_C_is_anonymous))
        new_type.set(ID_C_is_anonymous, true);
      new_symbol->type.swap(new_type);
    }
  }

  if(is_union)
  {
    // create union tag
    union_tag_typet tag_type(symbol_name);
    qualifiers.write(tag_type);
    type.swap(tag_type);
  }
  else
  {
    // create struct tag
    struct_tag_typet tag_type(symbol_name);
    qualifiers.write(tag_type);
    type.swap(tag_type);
  }

  if(has_body)
  {
    if(in_place_alignment.is_not_nil())
    {
      in_place_alignment.set(ID_C_type_alignment, true);
      type.add(ID_C_alignment) = in_place_alignment;
    }
    if(in_place_pragma_pack.is_not_nil())
      type.add(ID_C_pragma_pack) = in_place_pragma_pack;
  }
}

/// The class's vtable struct `virtual_table::<class>`, created on first use:
/// a class with a primary base (Itanium C++ ABI 2.4 II.1) embeds that base's
/// vtable struct as first member `@base` and shares its virtual pointer;
/// otherwise the class gets its own `@vtable_pointer` component.
irep_idt cpp_typecheckt::ensure_virtual_table(
  const symbolt &symbol,
  struct_typet::componentst &components)
{
  const irep_idt vt_name = "virtual_table::" + id2string(symbol.name);

  if(!symbol_table.has_symbol(vt_name))
  {
    // first time: create a virtual-table symbol type
    type_symbolt vt_symb_type{vt_name, struct_typet(), ID_cpp};
    vt_symb_type.base_name = "virtual_table::" + id2string(symbol.base_name);
    vt_symb_type.pretty_name = vt_symb_type.base_name;
    vt_symb_type.module = module;
    vt_symb_type.location = symbol.location;
    vt_symb_type.type.set(ID_name, vt_symb_type.name);
    // the tag expr2c prints for `struct <tag>' (nil otherwise)
    vt_symb_type.type.set(ID_tag, vt_symb_type.base_name);
    // a pointer to this type only ever points into one of the program's
    // virtual-table objects (remove_function_pointers resolves a virtual
    // call to the entries of those objects)
    vt_symb_type.type.set(ID_C_virtual_table, true);

    const bool failed = !symbol_table.insert(std::move(vt_symb_type)).second;
    CHECK_RETURN(!failed);

    // Itanium C++ ABI 2.4 II.1 (as implemented by g++ and clang; N5008
    // leaves the layout of a dynamic class to the implementation): a
    // class with a primary base -- its first non-virtual dynamic base --
    // shares that base's virtual pointer and adds no storage for its own
    // virtual functions; their vtable entries follow the primary base's
    // in the same vtable.  Modelled by embedding the primary base's
    // vtable struct as the first member `@base' of this class's vtable
    // struct: the shared pointer, cast to `virtual_table::<this class>*',
    // reaches the new entries.  A class without a primary base (a root
    // dynamic class, or one whose dynamic bases are all virtual) gets its
    // own virtual pointer.
    const irep_idt primary = primary_base(symbol.name);
    const std::vector<irep_idt> primary_chain =
      primary.empty() ? std::vector<irep_idt>{} : vtable_chain(primary);
    if(!primary_chain.empty())
    {
      struct_typet &vt_struct =
        to_struct_type(symbol_table.get_writeable_ref(vt_name).type);
      struct_typet::componentt base_vt(
        id2string(vt_name) + "::@base",
        struct_tag_typet(primary_chain.front()));
      base_vt.set_base_name("@base");
      base_vt.set_pretty_name("@base");
      base_vt.set(ID_access, ID_public);
      base_vt.add_source_location() = symbol.location;
      vt_struct.components().push_back(base_vt);
    }
    else
    {
      // add a virtual-table pointer
      struct_typet::componentt compo(
        id2string(symbol.name) + "::@vtable_pointer",
        pointer_type(struct_tag_typet(vt_name)));
      compo.set_base_name("@vtable_pointer");
      compo.set_pretty_name(id2string(symbol.base_name) + "@vtable_pointer");
      compo.set(ID_is_vtptr, true);
      compo.set(ID_access, ID_public);
      components.push_back(compo);
      put_compound_into_scope(compo);
    }
  }

  return vt_name;
}

/// N5008 [temp.variadic]/9.2, [dcl.fct]/1: expand the pack expansions among
/// the call arguments of the trailing-return-type of member function type
/// \p final_type to its replicated parameters `base$k`, as the body and the
/// mem-initializers are; then turn those names, not yet declared while the
/// type is checked, into lvalue placeholders of the parameters' types
/// ([expr.prim.id.unqual]/12: a named parameter is an lvalue, also when its
/// type is an rvalue reference).
/// \param final_type: the member's function type
/// \param pack_counts: the replicated function parameter packs' base names
///   and element counts
void cpp_typecheckt::expand_trailing_return_packs(
  typet &final_type,
  const std::map<irep_idt, std::size_t> &pack_counts)
{
  std::function<irep_idt(const irept &)> mi_ref_base =
    [&](const irept &n) -> irep_idt
  {
    if(n.id() == ID_name && pack_counts.count(n.get(ID_identifier)))
      return n.get(ID_identifier);
    for(const auto &s : n.get_sub())
      if(irep_idt r = mi_ref_base(s); !r.empty())
        return r;
    for(const auto &ns : n.get_named_sub())
      if(irep_idt r = mi_ref_base(ns.second); !r.empty())
        return r;
    return irep_idt{};
  };
  std::function<void(irept &, const irep_idt &, const irep_idt &)> mi_rename =
    [&](irept &n, const irep_idt &base, const irep_idt &repl)
  {
    if(n.id() == ID_name && n.get(ID_identifier) == base)
      n.set(ID_identifier, repl);
    for(auto &s : n.get_sub())
      mi_rename(s, base, repl);
    for(auto &ns : n.get_named_sub())
      mi_rename(ns.second, base, repl);
  };
  // a reference to a pack that is not in a nested pack expansion of \p n
  std::function<irep_idt(const irept &)> ref_base_outside_expansions =
    [&](const irept &n) -> irep_idt
  {
    if(n.id() == ID_name && pack_counts.count(n.get(ID_identifier)))
      return n.get(ID_identifier);
    for(const auto &s : n.get_sub())
    {
      if(s.get_bool(ID_ellipsis))
        continue;
      if(irep_idt r = ref_base_outside_expansions(s); !r.empty())
        return r;
    }
    for(const auto &ns : n.get_named_sub())
    {
      if(irep_idt r = ref_base_outside_expansions(ns.second); !r.empty())
        return r;
    }
    return irep_idt{};
  };
  // Outermost calls first: a pack expansion's pattern, and the copies of
  // one, name the pack's k-th element in all their nested calls --
  // `inv(p, fwd<Args>(args)...)', whose copies `fwd<B &>(args)' and
  // `fwd<int &>(args)' the template map may already have made, are
  // `fwd<B &>(args$0)' and `fwd<int &>(args$1)'.  (Renaming the nested
  // calls' `args' first made both `args$0'.)
  std::function<void(irept &)> expand_trailing_calls = [&](irept &n)
  {
    if(
      n.id() == ID_side_effect && n.get(ID_statement) == ID_function_call &&
      n.get_sub().size() >= 2)
    {
      irept::subt &args = n.get_sub()[1].get_sub();
      irept::subt new_args;
      bool changed = false;
      // The template map's type-pack expansion may have run first,
      // leaving one copy of the pattern per element, each still naming
      // the parameter pack: rename the k-th copy to `base$k'.
      std::map<irep_idt, std::size_t> copies_seen;
      for(const auto &arg : args)
      {
        if(!arg.get_bool(ID_ellipsis))
        {
          const irep_idt base = ref_base_outside_expansions(arg);
          if(base.empty())
          {
            new_args.push_back(arg);
            continue;
          }
          changed = true;
          irept copy = arg;
          const std::size_t k = copies_seen[base]++ % pack_counts.at(base);
          mi_rename(copy, base, id2string(base) + "$" + std::to_string(k));
          new_args.push_back(copy);
          continue;
        }
        const irep_idt base = mi_ref_base(arg);
        if(base.empty())
        {
          new_args.push_back(arg);
          continue;
        }
        changed = true;
        for(std::size_t k = 0; k < pack_counts.at(base); ++k)
        {
          irept copy = arg;
          copy.remove(ID_ellipsis);
          mi_rename(copy, base, id2string(base) + "$" + std::to_string(k));
          for(const auto &pa : template_map.pack_args_map)
          {
            if(pa.second.size() == pack_counts.at(base))
            {
              const std::string full = id2string(pa.first);
              const auto pp = full.rfind("::");
              replace_type_pack_ref(
                copy,
                pp != std::string::npos ? full.substr(pp + 2) : full,
                pa.second[k]);
            }
          }
          new_args.push_back(copy);
        }
      }
      if(changed)
        args.swap(new_args);
    }
    for(auto &sub : n.get_sub())
      expand_trailing_calls(sub);
    for(auto &named : n.get_named_sub())
    {
      if(named.first != ID_parameters)
        expand_trailing_calls(named.second);
    }
  };
  expand_trailing_calls(final_type);

  // The trailing-return-type is typechecked before the replicated
  // parameters are declared, but a decltype operand needs only their
  // types: each `base$k' becomes an lvalue placeholder of that
  // parameter's type ([expr.prim.id.unqual]/12: a named parameter is
  // an lvalue, also when its type is an rvalue reference).
  std::map<irep_idt, typet> replicated_types;
  for(const auto &param : final_type.find(ID_parameters).get_sub())
  {
    if(param.id() != ID_cpp_declaration)
      continue;
    const auto &d = to_cpp_declaration(param);
    if(d.declarators().empty())
      continue;
    const irep_idt name = d.declarators().front().name().get_base_name();
    if(id2string(name).find('$') != std::string::npos)
      replicated_types[name] = d.declarators().front().merge_type(d.type());
  }
  std::function<void(irept &)> placeholders = [&](irept &n)
  {
    if(
      n.id() == ID_cpp_name && n.get_sub().size() == 1 &&
      n.get_sub().front().id() == ID_name)
    {
      const auto it =
        replicated_types.find(n.get_sub().front().get(ID_identifier));
      if(it != replicated_types.end())
      {
        typet t = it->second;
        typecheck_type(t);
        if(is_reference(t) || is_rvalue_reference(t))
          t = to_reference_type(t).base_type();
        symbol_exprt placeholder{irep_idt{}, t};
        placeholder.set(ID_C_lvalue, true);
        exprt wrapped = placeholder;
        already_typechecked_exprt::make_already_typechecked(wrapped);
        n = wrapped;
        return;
      }
    }
    for(auto &sub : n.get_sub())
      placeholders(sub);
    for(auto &named : n.get_named_sub())
    {
      if(named.first != ID_parameters)
        placeholders(named.second);
    }
  };
  if(!replicated_types.empty())
    placeholders(final_type);
}

void cpp_typecheckt::typecheck_compound_declarator(
  const symbolt &symbol,
  const cpp_declarationt &declaration,
  cpp_declaratort &declarator,
  struct_typet::componentst &components,
  const irep_idt &access,
  bool is_static,
  bool is_typedef,
  bool is_mutable)
{
  bool is_cast_operator = declaration.type().id() == "cpp-cast-operator";

  // Visual C++'s `__if_exists' groups in braced initializer lists (a default
  // member initializer), with the class's members declared so far in scope
  if(cpp_parse_tree.has_msc_if_exists_initializer)
    expand_msc_if_exists_initializers(declarator);

  if(is_cast_operator)
  {
    PRECONDITION(
      declarator.name().get_sub().size() == 2 &&
      declarator.name().get_sub().front().id() == ID_operator);

    typet type = static_cast<typet &>(declarator.name().get_sub()[1]);
    declarator.type().add_subtype() = type;
    typecheck_type(type);

    cpp_namet::namet name("(" + cpp_type2name(type) + ")");
    declarator.name().get_sub().back().swap(name);
  }

  typet final_type = declarator.merge_type(declaration.type());

  // N5008 [temp.variadic]/9: a function/constructor parameter that is a pack
  // expansion `Pattern...` over a pack of length N is instantiated as N
  // parameters, one per pack element (the i-th replacing the pack with its
  // i-th element).  For a class-member function the parameter list is finalised
  // here; the single-element shortcut (the pack name substituted by its one
  // element) covers N==1 and the empty-pack drop after typecheck_type covers
  // N==0, but N>=2 needs genuine replication.  Mirror the free-function
  // expander in instantiate_template: replace the pack-expansion parameter with
  // one parameter per element, named `base$k`, so the body/member-initializer
  // expansion in typecheck_method_bodies can refer to them by that name.  Act
  // only for N>=2 so the established single-element/empty paths are untouched.
  if(
    (final_type.id() == ID_code || final_type.id() == ID_function_type) &&
    (!template_map.pack_args_map.empty() ||
     !template_map.pack_size_map.empty()))
  {
    std::map<std::string, const std::vector<typet> *> pack_by_short;
    for(const auto &pa : template_map.pack_args_map)
    {
      const std::string full = id2string(pa.first);
      auto p = full.rfind("::");
      pack_by_short[p != std::string::npos ? full.substr(p + 2) : full] =
        &pa.second;
    }
    // Short names of packs that are empty in this instantiation (N == 0).
    // These are recorded in pack_size_map with value 0 and -- being empty --
    // have no pack_args_map entry, so they must be recognised separately.
    std::set<std::string> empty_pack_shorts;
    for(const auto &ps : template_map.pack_size_map)
    {
      if(ps.second != 0)
        continue;
      const std::string full = id2string(ps.first);
      auto p = full.rfind("::");
      const std::string sn = p != std::string::npos ? full.substr(p + 2) : full;
      if(!pack_by_short.count(sn))
        empty_pack_shorts.insert(sn);
    }

    // Return the element types of a pack referenced (by short name) anywhere
    // within a parameter node, or nullptr if none is referenced.
    std::function<const std::vector<typet> *(const irept &)> referenced_pack =
      [&](const irept &n) -> const std::vector<typet> *
    {
      if(n.id() == ID_name)
      {
        auto it = pack_by_short.find(id2string(n.get(ID_identifier)));
        if(it != pack_by_short.end())
          return it->second;
      }
      for(const auto &s : n.get_sub())
        if(const auto *r = referenced_pack(s))
          return r;
      for(const auto &ns : n.get_named_sub())
        if(const auto *r = referenced_pack(ns.second))
          return r;
      return nullptr;
    };

    // Return the short name of an empty pack referenced within a parameter
    // node, or empty if none.
    std::function<irep_idt(const irept &)> referenced_empty_pack =
      [&](const irept &n) -> irep_idt
    {
      if(
        n.id() == ID_name &&
        empty_pack_shorts.count(id2string(n.get(ID_identifier))))
        return n.get(ID_identifier);
      for(const auto &s : n.get_sub())
        if(irep_idt r = referenced_empty_pack(s); !r.empty())
          return r;
      for(const auto &ns : n.get_named_sub())
        if(irep_idt r = referenced_empty_pack(ns.second); !r.empty())
          return r;
      return irep_idt{};
    };

    irept::subt &params = final_type.add(ID_parameters).get_sub();
    irept::subt new_params;
    irept expanded_record(ID_tuple);
    for(auto &param : params)
    {
      // Only a genuine *function parameter pack* -- a top-level `...` on the
      // declarator, e.g. `_Tail... t` / `const _Tail&... t` -- is replicated.
      // A parameter whose type merely *contains* the pack nested inside a
      // template-argument list (e.g. `Base<_T...> &b`) is a single parameter
      // ([temp.variadic]/6.8) and must be left alone.
      bool is_pack = false;
      if(param.id() == ID_cpp_declaration)
      {
        const auto &d = to_cpp_declaration(param);
        if(
          !d.declarators().empty() &&
          (d.declarators().front().type().get_bool(ID_ellipsis) ||
           d.declarators().front().get_bool(ID_ellipsis)))
          is_pack = true;
      }

      // N5008 [temp.variadic]/16: an empty pack expansion produces an empty
      // list.  A function parameter pack that is empty in this instantiation
      // contributes no parameter (dropped by the empty-pack handling after
      // typecheck_type); record its base name so the member-initializer
      // expansion below removes any use written by the parameter name
      // (`_Inherited(t...)` -> `_Inherited()`).  The legacy empty-pack
      // member-initializer removal only matches the pack *type* name, so a
      // use written purely by the parameter name would otherwise survive and
      // fail to resolve.
      if(is_pack && referenced_pack(param) == nullptr)
      {
        const irep_idt empty_short = referenced_empty_pack(param);
        if(!empty_short.empty())
        {
          irep_idt base_name;
          auto &d0 = to_cpp_declaration(param).declarators().front();
          for(const auto &sub : d0.name().get_sub())
            if(sub.id() == ID_name)
            {
              base_name = sub.get(ID_identifier);
              break;
            }
          if(!base_name.empty())
          {
            irept entry(base_name);
            entry.set_size_t(ID_size, 0);
            expanded_record.get_sub().push_back(entry);
          }
        }
      }

      const std::vector<typet> *elems =
        is_pack ? referenced_pack(param) : nullptr;
      // A pack parameter whose PATTERN no longer names the pack: an
      // earlier scalar substitution can replace the pack reference in
      // the declaration's type with the FIRST deduced element (the
      // `_Args&&... __args` of a member template instance arrives
      // here with type `tag-symbolish` instead of `_Args`), while the
      // declarator still carries the `...`.  N5008 [temp.variadic]/9:
      // the expansion must still produce one parameter per pack
      // element; when exactly one non-empty pack is bound, it is the
      // authoritative element source (a function parameter pack of a
      // member template instance can only be that member's own pack).
      if(
        elems == nullptr && is_pack && referenced_empty_pack(param).empty() &&
        instantiating_member_function_template)
      {
        // Only when the pattern is fully CONCRETIZED: if any name in
        // the parameter still spells a template parameter (matched by
        // suffix against the map), the established per-name paths are
        // responsible and the fallback must stay out of their way
        // (std::function's `_ArgTypes...` patterns regressed when it
        // fired for them).
        std::function<bool(const irept &)> names_a_parameter =
          [&](const irept &n) -> bool
        {
          if(n.id() == ID_name)
          {
            const std::string nm = id2string(n.get(ID_identifier));
            const auto matches_suffix = [&nm](const irep_idt &key)
            {
              const std::string k = id2string(key);
              const auto pos = k.rfind("::");
              return (pos != std::string::npos ? k.substr(pos + 2) : k) == nm;
            };
            for(const auto &e : template_map.type_map)
              if(matches_suffix(e.first))
                return true;
            for(const auto &e : template_map.pack_args_map)
              if(matches_suffix(e.first))
                return true;
            for(const auto &e : template_map.pack_size_map)
              if(matches_suffix(e.first))
                return true;
          }
          for(const auto &sub : n.get_sub())
            if(names_a_parameter(sub))
              return true;
          for(const auto &ns : n.get_named_sub())
            if(ns.first != ID_C_source_location && names_a_parameter(ns.second))
              return true;
          return false;
        };
        if(!names_a_parameter(param.find(ID_type)))
        {
          const std::vector<typet> *only_pack = nullptr;
          std::size_t n_nonempty = 0;
          for(const auto &pa : template_map.pack_args_map)
          {
            if(pa.second.empty())
              continue;
            ++n_nonempty;
            only_pack = &pa.second;
          }
          if(n_nonempty == 1)
            elems = only_pack;
        }
      }
      if(elems == nullptr || elems->size() < 2)
      {
        new_params.push_back(param);
        continue;
      }

      auto &d0 = to_cpp_declaration(param).declarators().front();
      irep_idt base_name;
      for(const auto &sub : d0.name().get_sub())
        if(sub.id() == ID_name)
        {
          base_name = sub.get(ID_identifier);
          break;
        }
      for(std::size_t k = 0; k < elems->size(); ++k)
      {
        irept copy = param;
        auto &dc = to_cpp_declaration(copy);
        // N5008 [temp.variadic]/9: the k-th expansion substitutes the k-th
        // pack element INTO the pattern; the pattern's cv-qualifiers are
        // part of it.  The pattern of `const _Elements&... __elements`
        // (libstdc++ tuple's converting constructor) parses as a
        // merged_type [const, cpp_name(_Elements)]; wholesale replacement
        // with the element would drop the `const`, making the replicated
        // parameter a non-const `_Elements&` that cannot bind an rvalue
        // argument ([dcl.init.ref]/5), so the constructor is wrongly
        // removed from the overload set.  Carry the pattern's
        // cv-qualifiers onto the (already type-checked) element.
        typet elem_k = (*elems)[k];
        if(dc.type().id() == ID_merged_type)
        {
          for(const irept &msub : dc.type().get_sub())
          {
            if(msub.id() == ID_const)
              elem_k.set(ID_C_constant, true);
            else if(msub.id() == ID_volatile)
              elem_k.set(ID_C_volatile, true);
          }
        }
        dc.type() = elem_k;
        auto &decl = dc.declarators().front();
        decl.type().remove(ID_ellipsis);
        decl.remove(ID_ellipsis);
        const std::string nm = id2string(base_name) + "$" + std::to_string(k);
        for(auto &sub : decl.name().get_sub())
          if(sub.id() == ID_name)
          {
            sub.set(ID_identifier, nm);
            break;
          }
        new_params.push_back(copy);
      }
      // Record the expansion (base name -> count) so typecheck_method_bodies
      // can expand the matching pack-expansion uses in this function's body /
      // member-initializer list to the same `base$k` names.
      irept entry(base_name);
      entry.set_size_t(ID_size, elems->size());
      expanded_record.get_sub().push_back(entry);
    }
    params.swap(new_params);
    if(!expanded_record.get_sub().empty())
    {
      // Expand pack-expansion uses in the constructor's member-initializer
      // argument lists to the replicated parameter names, e.g.
      // `_Inherited(t...)` -> `_Inherited(t$0, t$1)`.  The parser drops the
      // `...` on these arguments (as it does on call arguments), and a
      // parameter pack may only appear in a pack expansion, so any argument
      // that references a replicated pack's base name is one and is replaced by
      // one copy per element.  This must happen before
      // check_member_initializers
      // converts the initializer list below; the method-body drain handles the
      // ordinary body but the initializer list is converted here.
      std::map<irep_idt, std::size_t> pack_counts;
      for(const auto &e : expanded_record.get_sub())
        pack_counts[e.id()] = e.get_size_t(ID_size);

      std::function<irep_idt(const irept &)> mi_ref_base =
        [&](const irept &n) -> irep_idt
      {
        if(n.id() == ID_name && pack_counts.count(n.get(ID_identifier)))
          return n.get(ID_identifier);
        for(const auto &s : n.get_sub())
          if(irep_idt r = mi_ref_base(s); !r.empty())
            return r;
        for(const auto &ns : n.get_named_sub())
          if(irep_idt r = mi_ref_base(ns.second); !r.empty())
            return r;
        return irep_idt{};
      };
      std::function<void(irept &, const irep_idt &, const irep_idt &)>
        mi_rename = [&](irept &n, const irep_idt &base, const irep_idt &repl)
      {
        if(n.id() == ID_name && n.get(ID_identifier) == base)
          n.set(ID_identifier, repl);
        for(auto &s : n.get_sub())
          mi_rename(s, base, repl);
        for(auto &ns : n.get_named_sub())
          mi_rename(ns.second, base, repl);
      };

      expand_trailing_return_packs(final_type, pack_counts);

      irept &inits = declarator.member_initializers();
      // N5008 [temp.variadic]/9: a mem-initializer that is ITSELF a pack
      // expansion (`leaf<T>(u)...` paired with a base-specifier pack,
      // recorded by the parser via ID_ellipsis) expands to one
      // mem-initializer per element, all packs it mentions expanding in
      // lock-step: the function parameter pack `u` becomes `u$k` and any
      // template type pack in the mem-initializer-id (`leaf<T>`) is
      // substituted with its k-th element.
      if(inits.is_not_nil())
      {
        irept::subt expanded_inits;
        bool any_whole = false;
        for(auto &init : inits.get_sub())
        {
          irep_idt fn_pack;
          if(init.get_bool(ID_ellipsis))
            fn_pack = mi_ref_base(init);
          std::size_t arity = 0;
          bool arity_known = false;
          if(!fn_pack.empty())
          {
            arity = pack_counts[fn_pack];
            arity_known = arity > 0;
          }
          // N5008 [temp.variadic]/8,9: a mem-initializer pack expansion
          // need not mention a FUNCTION parameter pack at all --
          // `__tuple_leaf<_Ul, _Tl>()...` (libc++ __tuple_impl's
          // default-constructed tail leaves) expands in lockstep over
          // TEMPLATE parameter packs only.  Its arity is the (common,
          // /5) length of the referenced template packs; an EMPTY pack
          // expansion produces zero mem-initializers, i.e. the
          // initializer is dropped, NOT kept with a dangling `...`
          // (which failed to convert and silently discarded the whole
          // constructor body).
          if(init.get_bool(ID_ellipsis) && !arity_known)
          {
            std::size_t tp_arity = 0;
            bool found = false, consistent = true;
            std::function<void(const irept &)> scan = [&](const irept &n)
            {
              if(n.id() == ID_name)
              {
                const std::string sn = id2string(n.get(ID_identifier));
                auto probe = [&](std::size_t len)
                {
                  if(!found)
                  {
                    tp_arity = len;
                    found = true;
                  }
                  else if(tp_arity != len)
                    consistent = false;
                };
                for(const auto &pa : template_map.pack_args_map)
                {
                  const std::string full = id2string(pa.first);
                  auto pp = full.rfind("::");
                  if(
                    (pp != std::string::npos ? full.substr(pp + 2) : full) ==
                    sn)
                    probe(pa.second.size());
                }
                for(const auto &pe : template_map.pack_expr_map)
                {
                  const std::string full = id2string(pe.first);
                  auto pp = full.rfind("::");
                  if(
                    (pp != std::string::npos ? full.substr(pp + 2) : full) ==
                    sn)
                    probe(pe.second.size());
                }
                if(!found)
                {
                  for(const auto &ps : template_map.pack_size_map)
                  {
                    if(ps.second != 0)
                      continue;
                    const std::string full = id2string(ps.first);
                    auto pp = full.rfind("::");
                    if(
                      (pp != std::string::npos ? full.substr(pp + 2) : full) ==
                      sn)
                      probe(0);
                  }
                }
              }
              for(const auto &c : n.get_sub())
                scan(c);
              for(const auto &c : n.get_named_sub())
                scan(c.second);
            };
            scan(init);
            if(found && consistent)
            {
              arity = tp_arity;
              arity_known = true;
              if(arity == 0)
              {
                // zero-length expansion: contributes no mem-initializers
                any_whole = true;
                continue;
              }
            }
          }
          if(init.get_bool(ID_ellipsis) && arity_known && arity > 0)
          {
            any_whole = true;
            for(std::size_t k = 0; k < arity; ++k)
            {
              irept copy = init;
              copy.remove(ID_ellipsis);
              mi_rename(
                copy, fn_pack, id2string(fn_pack) + "$" + std::to_string(k));
              std::map<std::string, typet> elem_by_short;
              for(const auto &pa : template_map.pack_args_map)
              {
                if(pa.second.size() <= k)
                  continue;
                const std::string full = id2string(pa.first);
                auto pp = full.rfind("::");
                elem_by_short
                  [pp != std::string::npos ? full.substr(pp + 2) : full] =
                    pa.second[k];
              }
              // N5008 [temp.variadic]/9 likewise for NON-TYPE packs: the
              // k-th VALUE substitutes for a bare reference to the pack.
              // libc++ __tuple_impl's delegating constructor initializes
              //   __tuple_leaf<_Uf>(std::forward<_Up>(__u))...
              // where _Uf is the ctor template's own INDEX pack: without
              // the value substitution both expanded initializers kept
              // `_Uf` (later resolved through the scalar convenience
              // entry, i.e. element 0), so EVERY leaf call targeted
              // __tuple_leaf<0> and the second element was lost.
              std::map<std::string, exprt> elem_expr_by_short;
              for(const auto &pe : template_map.pack_expr_map)
              {
                if(pe.second.size() <= k)
                  continue;
                const std::string full = id2string(pe.first);
                auto pp = full.rfind("::");
                elem_expr_by_short
                  [pp != std::string::npos ? full.substr(pp + 2) : full] =
                    pe.second[k];
              }
              std::function<void(irept &)> subst_tp = [&](irept &nn)
              {
                if(
                  nn.id() == ID_cpp_name && nn.get_sub().size() == 1 &&
                  nn.get_sub().front().id() == ID_name)
                {
                  const std::string sn =
                    id2string(nn.get_sub().front().get(ID_identifier));
                  auto it = elem_by_short.find(sn);
                  if(it != elem_by_short.end())
                  {
                    // the cpp_name sits where a TYPE is expected (the
                    // `type` of a template argument); substitute the
                    // element type directly
                    nn = it->second;
                    return;
                  }
                  auto it2 = elem_expr_by_short.find(sn);
                  if(it2 != elem_expr_by_short.end())
                  {
                    nn = it2->second;
                    return;
                  }
                }
                for(auto &c : nn.get_sub())
                  subst_tp(c);
                for(auto &c : nn.get_named_sub())
                  subst_tp(c.second);
              };
              irept &mi_name = copy.add(ID_member);
              for(auto &sub : mi_name.get_sub())
                if(sub.id() == ID_template_args)
                  subst_tp(sub);
              for(auto &a : copy.get_sub())
                subst_tp(a);
              expanded_inits.push_back(std::move(copy));
            }
            continue;
          }
          expanded_inits.push_back(init);
        }
        if(any_whole)
          inits.get_sub().swap(expanded_inits);
      }
      if(inits.is_not_nil())
      {
        for(auto &init : inits.get_sub())
        {
          // The member-initializer's operands (get_sub) are its argument
          // list; the initialised base/member name is in a named sub.
          irept::subt &args = init.get_sub();
          irept::subt new_args;
          for(auto &arg : args)
          {
            // Expand only an argument that is *itself* a pack expansion: one
            // carrying an explicit `...` (ID_ellipsis) or a bare reference to
            // the pack (a cpp_name whose base name is the pack -- the parser
            // may drop the `...` on these).  An argument that merely *contains*
            // the pack nested inside a larger expression -- e.g.
            // `fsum(rest...)` as the initializer expression of `sum(fsum(rest
            // ...))` -- is a single argument whose pack expansion sits on the
            // inner call's argument; it is expanded at that inner level by
            // typecheck_method_bodies when the body is drained.  Expanding it
            // here would wrongly duplicate the whole initializer expression
            // (`sum(fsum(rest$0), fsum(rest$1))`).
            const irep_idt base =
              (arg.get_bool(ID_ellipsis) || arg.id() == ID_cpp_name)
                ? mi_ref_base(arg)
                : irep_idt{};
            if(!base.empty())
            {
              const std::size_t n = pack_counts[base];
              for(std::size_t k = 0; k < n; ++k)
              {
                irept copy = arg;
                copy.remove(ID_ellipsis);
                mi_rename(
                  copy, base, id2string(base) + "$" + std::to_string(k));
                // N5008 [temp.variadic]/8-9: a pack expansion expands ALL packs
                // it mentions in lock-step.  Having renamed the function
                // parameter pack `base` to `base$k`, replace any PARALLEL
                // template TYPE pack in the same pattern (e.g. the `_U` in
                // `static_cast<_U&&>(u)...`, the std::forward forwarding-
                // reference idiom of std::tuple's constructor) by its k-th
                // element type; otherwise it is left as an unsubstituted pack
                // name, yielding a static_cast type mismatch and an
                // uninitialised member.
                {
                  std::map<std::string, typet> elem_by_short;
                  for(const auto &pa : template_map.pack_args_map)
                  {
                    if(pa.second.size() <= k)
                      continue;
                    const std::string full = id2string(pa.first);
                    auto pp = full.rfind("::");
                    elem_by_short
                      [pp != std::string::npos ? full.substr(pp + 2) : full] =
                        pa.second[k];
                  }
                  if(!elem_by_short.empty())
                  {
                    std::function<void(irept &)> subst_type = [&](irept &nn)
                    {
                      if(
                        nn.id() == ID_cpp_name && nn.get_sub().size() == 1 &&
                        nn.get_sub().front().id() == ID_name)
                      {
                        auto it = elem_by_short.find(
                          id2string(nn.get_sub().front().get(ID_identifier)));
                        if(it != elem_by_short.end())
                        {
                          nn = it->second;
                          return;
                        }
                      }
                      for(auto &s : nn.get_sub())
                        subst_type(s);
                      for(auto &ns : nn.get_named_sub())
                        subst_type(ns.second);
                    };
                    subst_type(copy);
                  }
                }
                new_args.push_back(copy);
              }
            }
            else
              new_args.push_back(arg);
          }
          args.swap(new_args);
        }
      }

      // merge with a record left by template_mapt::expand_parameter_packs
      // (an enclosing class pack expanded before this declarator was seen)
      irept &record = final_type.add(irep_idt{"#expanded_param_packs"});
      for(const auto &e : expanded_record.get_sub())
        record.get_sub().push_back(e);
    }
  }

  {
    // N5008 [temp.variadic]/9: a data member whose type is a function pointer
    // whose pointee parameter list contains a pack expansion of an enclosing
    // class template parameter pack -- e.g. `int (*fp)(A...)` in a *primary*
    // variadic class template `S<A...>` -- must have that pack expanded into
    // one parameter per deduced element.  The partial-specialization
    // instantiation path runs template_mapt::apply over the member types
    // (which expands such a pointee, see the apply pointer branches), but the
    // primary-template path type-checks the member declarator here instead, so
    // the pointee pack would otherwise be substituted as a single (scalar)
    // element, collapsing `int (*)(A...)` to `int (*)(<first>)` so that an
    // assignment of a matching function (`s.fp = add`) no longer binds.
    // expand_parameter_packs is a no-op unless the pointee is a function type
    // with a parameter naming a pack recorded in pack_args_map (the class
    // pack); method members are handled by the dedicated block above.
    // A member TYPEDEF of such a function pointer type (libstdc++'s
    // `_Res (*_Invoker_type)(const _Any_data&, _ArgTypes&&...)` spelled
    // with `typedef` rather than `using`) needs the same expansion: left
    // collapsed, the invoker call in `operator()` had the wrong arity.
    if(
      (final_type.id() == ID_pointer ||
       final_type.id() == ID_frontend_pointer) &&
      (!template_map.pack_args_map.empty() ||
       !template_map.pack_size_map.empty()))
    {
      typet &pointee = to_type_with_subtype(final_type).subtype();
      if(pointee.id() == ID_code || pointee.id() == ID_function_type)
        template_map.expand_parameter_packs(pointee);
    }

    bool is_function_member =
      final_type.id() == ID_code || final_type.id() == ID_function_type;
    bool old_suppress = suppress_elaborate;
    if(
      is_function_member &&
      config.ansi_c.preprocessor == configt::ansi_ct::preprocessort::CLANG)
      suppress_elaborate = true;
    try
    {
      typecheck_type(final_type);
    }
    catch(...)
    {
      suppress_elaborate = old_suppress;
      throw;
    }
    suppress_elaborate = old_suppress;

    // N5008 [dcl.typedef]/2: a member alias-declaration of function type
    // (libc++'s `using __callback_fn_t = void(__stop_callback_base *)
    // noexcept;')
    if(is_typedef && final_type.id() == ID_code)
      convert_parsed_parameters(to_code_type(final_type));

    // N5008 [class.mem.general]/19: a non-static data member shall have a
    // complete type, and [temp.inst]/2: the specialization is implicitly
    // instantiated when completeness affects the semantics.  An instance
    // named only through a typedef/alias has its elaboration deferred to
    // first use (convert_non_template_declaration), and this member IS that
    // use: without it the class was laid out with an incomplete member type
    // (no size, no alignment -- `struct F { uint8_t t; aligned_alias_t w; }'
    // lost its padding).  Arrays of such a type likewise.
    if(!is_function_member && !is_static && !is_typedef)
    {
      const typet *element = &final_type;
      while(element->id() == ID_array)
        element = &to_array_type(*element).element_type();
      if(element->id() == ID_struct_tag || element->id() == ID_union_tag)
        elaborate_class_template(*element);
    }

    // N5008 [temp.variadic]/16: a function/constructor parameter that is a pack
    // expansion over a pack empty in this instantiation contributes no
    // parameters.  Such a parameter resolves to the empty_typet zero-length
    // sentinel (see convert_template_parameter); drop it -- e.g. the trailing
    // `_Tail... __tail` of `_Tuple_impl(_Head, _Tail...)` in the recursion
    // base.  Only unwrap *references* (`const _Tail&...`); a legitimate `void*`
    // must not be unwrapped and dropped.
    if(is_function_member && final_type.id() == ID_code)
    {
      auto &params = to_code_type(final_type).parameters();
      const auto is_empty_pack_param = [](const typet &t)
      {
        const typet *u = &t;
        while(
          (u->id() == ID_pointer || u->id() == ID_frontend_pointer) &&
          (u->get_bool(ID_C_reference) || u->get_bool(ID_C_rvalue_reference)))
          u = &to_type_with_subtype(*u).subtype();
        return u->id() == ID_empty;
      };
      params.erase(
        std::remove_if(
          params.begin(),
          params.end(),
          [&](const code_typet::parametert &p)
          { return is_empty_pack_param(p.type()); }),
        params.end());
    }

    // A finalised function type must not retain an unconverted
    // `frontend_pointer` parameter.  This can happen for a member of a
    // template class instantiation whose parameter type came from a
    // substituted template parameter pack that was a reference/pointer —
    // e.g. std::function<R(ArgTypes...)>::operator()(ArgTypes...) with a
    // reference parameter.  Convert such parameters to their proper
    // pointer/reference type so overload resolution can form the
    // argument conversion ([over.match]); for ordinary, already-formed
    // parameters this is a no-op.
    // The same holds one level down: a parameter whose type is a POINTER TO
    // FUNCTION with the class's pack in its parameter list -- `fn(R (*g)
    // (A...))` of a `fn<R(A...)>` specialization instantiated with a
    // reference argument type -- gets the pack elements substituted as raw
    // frontend_pointers too; left unconverted, the constructor took a
    // `void (*)(<<type:frontend_pointer>>)` no argument could match.
    if(is_function_member && final_type.id() == ID_code)
    {
      std::function<void(typet &)> convert_frontend_pointers = [&](typet &t)
      {
        if(t.id() == ID_frontend_pointer)
        {
          cpp_convert_plain_type(t, get_message_handler());
          typecheck_type(t);
        }
        else if(t.id() == ID_pointer)
          convert_frontend_pointers(to_pointer_type(t).base_type());
        else if(t.id() == ID_code)
        {
          for(auto &param : to_code_type(t).parameters())
            convert_frontend_pointers(param.type());
        }
      };
      for(auto &param : to_code_type(final_type).parameters())
        convert_frontend_pointers(param.type());
    }
  }

  if(final_type.id() == ID_empty && !declaration.is_typedef())
  {
    // During template instantiation, a member's type may resolve to void
    // (e.g., __aligned_membuf<void> in variant). Skip such members
    // instead of erroring — they are intentionally disabled by SFINAE
    // or never used at runtime.
    if(!instantiation_stack.empty())
      return;
    error().source_location = declaration.type().source_location();
    error() << "void-typed member not permitted" << eom;
    throw 0;
  }

  cpp_namet cpp_name;
  cpp_name.swap(declarator.name());

  irep_idt base_name;

  if(cpp_name.is_nil())
  {
    // Yes, there can be members without name: N5008 [class.bit]/2, an
    // unnamed bit-field.  It is not a member (not put into scope, not
    // initialisable), but it occupies its bits in the layout, so it gets an
    // anonymous component like the C front end's `$anonN'.
    base_name = irep_idt();
  }
  else if(cpp_name.is_simple_name())
  {
    base_name = cpp_name.get_base_name();
  }
  else
  {
    error().source_location = cpp_name.source_location();
    error() << "declarator in compound needs to be simple name" << eom;
    throw 0;
  }

  // NOLINTNEXTLINE(readability/identifiers)
  bool is_method = !is_typedef && final_type.id() == ID_code;
  // N5008 [class.free]/1, /3: any allocation or deallocation function for a
  // class is a static member, even if not explicitly declared static
  if(
    is_method &&
    (base_name == "operatorcpp_new" || base_name == "operatorcpp_new[]" ||
     base_name == "operatorcpp_delete" || base_name == "operatorcpp_delete[]"))
  {
    is_static = true;
  }
  bool is_constructor = declaration.is_constructor();
  bool is_destructor = declaration.is_destructor();
  bool is_virtual = declaration.member_spec().is_virtual();
  bool is_explicit = declaration.member_spec().is_explicit();
  // N5008 [dcl.fct.spec]/4: explicit(false) declares a converting
  // constructor -- every `explicit(...)' was taken as explicit, so the
  // conditionally-explicit constructors of std::pair, std::tuple and
  // std::optional rejected copy-initialization
  if(
    is_explicit &&
    declaration.member_spec().find(ID_C_explicit_condition).is_not_nil())
  {
    exprt condition = static_cast<const exprt &>(
      declaration.member_spec().find(ID_C_explicit_condition));
    try
    {
      sfinae_contextt guard{*this};
      // [dcl.fct.spec]/4: a contextually converted constant expression, in
      // which a constexpr function is evaluated -- libstdc++'s pair has
      // `explicit(!_S_convertible<_U1, _U2>())'
      constant_expression_contextt constant_expression_guard{*this};
      typecheck_expr(condition);
      implicit_typecast_bool(condition);
      make_constant(condition);
      if(condition.is_false())
        is_explicit = false;
    }
    catch(...)
    {
      // not evaluable here: keep the conservative `explicit'
    }
  }
  bool is_inline = declaration.member_spec().is_inline();

  final_type.set(ID_C_member_name, symbol.name);

  // first do some sanity checks

  if(is_virtual && !is_method)
  {
    error().source_location = cpp_name.source_location();
    error() << "only methods can be virtual" << eom;
    throw 0;
  }

  if(is_inline && !is_method)
  {
    // C++17 allows inline variables (static inline data members).
    // Just ignore the inline specifier for non-methods.
    is_inline = false;
  }

  if(is_virtual && is_static)
  {
    error().source_location = cpp_name.source_location();
    error() << "static methods cannot be virtual" << eom;
    throw 0;
  }

  if(is_cast_operator && is_static)
  {
    error().source_location = cpp_name.source_location();
    error() << "cast operators cannot be static" << eom;
    throw 0;
  }

  if(is_constructor && is_virtual)
  {
    error().source_location = cpp_name.source_location();
    error() << "constructors cannot be virtual" << eom;
    throw 0;
  }

  if(!is_constructor && !is_cast_operator && is_explicit)
  {
    error().source_location = cpp_name.source_location();
    error() << "only constructors and conversion operators can be explicit"
            << eom;
    throw 0;
  }

  if(is_constructor && base_name != symbol.base_name)
  {
    error().source_location = cpp_name.source_location();
    error() << "member function must return a value or void" << eom;
    throw 0;
  }

  if(is_destructor && base_name != "~" + id2string(symbol.base_name))
  {
    error().source_location = cpp_name.source_location();
    error() << "destructor with wrong name" << eom;
    throw 0;
  }

  // now do actual work

  irep_idt identifier;

  // N5008 [class.union.anon]/1: the members of an anonymous union (and of an
  // anonymous struct, a GNU extension), named "#anon_<n>", are members of
  // the scope it is declared in, and keep their simple names.  Only the scope
  // OF such a class counts: looking for "#anon" anywhere in the scope's
  // prefix also matched the members of a class template specialization
  // whose arguments name an unnamed enumeration (`tup<#anonE#...>') and of
  // classes in an unnamed namespace (#anon_ns), whose members then had the
  // names of their bases' same-named members: the base's typedef was found
  // for the derived class's (std::tuple's _Inherited with libstdc++), and a
  // data member hiding a base's one failed an invariant in symex.
  const bool in_anonymous_class =
    id2string(cpp_scopes.current_scope().base_name).compare(0, 6, "#anon_") ==
    0;
  if(!in_anonymous_class || is_method || is_static)
  {
    // Identifiers for methods include the scope prefix.
    // Identifiers for static members include the scope prefix.
    identifier = cpp_scopes.current_scope().prefix + id2string(base_name);
    // N5008 [temp.pre]/3 + [temp.type]/1: each specialization of a static
    // data member template (`template <class T> static constexpr bool
    // __exactly_once = ...;`, std::variant) is a distinct variable; encode
    // the instantiation suffix as for member function templates, or the
    // second specialization is a "redeclaration" of the first.
    if(
      is_static && !is_method &&
      declarator.get_bool("#member_fn_template_instance"))
    {
      identifier =
        id2string(identifier) + id2string(cpp_scopes.current_scope().suffix);
    }
  }
  else
  {
    // otherwise, we keep them simple
    identifier = base_name;
  }

  if(base_name.empty() && final_type.id() == ID_c_bit_field)
  {
    identifier = cpp_scopes.current_scope().prefix + "$anon_bit_field" +
                 std::to_string(components.size());
  }

  struct_typet::componentt component(identifier, final_type);
  component.set(ID_access, access);
  component.set_base_name(base_name);
  component.set_pretty_name(base_name);
  component.add_source_location() = cpp_name.source_location();
  if(base_name.empty() && final_type.id() == ID_c_bit_field)
    component.set_anonymous(true);

  // N5008 [dcl.attr.nouniqueaddr]/1: a potentially-overlapping member.
  // Visual Studio ignores [[no_unique_address]] and honours its own
  // [[msvc::no_unique_address]].
  if(!is_static && !is_typedef)
  {
    const bool visual_studio =
      config.ansi_c.mode == configt::ansi_ct::flavourt::VISUAL_STUDIO;
    if(declaration.get_bool(
         visual_studio ? irep_idt{"msvc_no_unique_address"}
                       : irep_idt{"no_unique_address"}))
    {
      component.set("#no_unique_address", true);
    }
  }

  if(declarator.get_bool("#member_fn_template_instance"))
    component.set("#member_fn_template_instance", true);

  // a trailing requires-clause ([dcl.decl.general]/4); see the same-signature
  // deleted-twin handling at the end of this function
  if(
    declarator.find(ID_C_requires_clause).is_not_nil() &&
    declarator.find(ID_C_requires_clause).id() != ID_nil)
  {
    component.set("#constrained", true);
    // N5008 [over.match.viable]/3, [temp.inst]/17: the requires-clause of
    // a non-template member of a class template specialization (the only
    // kind of non-template function a trailing requires-clause may
    // constrain, [dcl.decl.general]/4) is not instantiated with the class;
    // its satisfaction is determined when the member is a candidate
    // (member_constraints_satisfied), with the class's arguments bound.
    if(!declaration.is_template() && !is_typedef)
      component.type().add("#member_requires") =
        declarator.find(ID_C_requires_clause);
  }

  if(cpp_name.is_operator())
  {
    component.set(ID_is_operator, true);
    component.type().set(ID_C_is_operator, true);
  }

  if(is_cast_operator)
    component.set(ID_is_cast_operator, true);

  if(is_explicit)
    component.set(ID_is_explicit, true);

  // either blank, const, volatile, or const volatile
  const typet &method_qualifier =
    static_cast<const typet &>(declarator.add(ID_method_qualifier));

  if(is_static)
  {
    component.set(ID_is_static, true);
    component.type().set(ID_C_is_static, true);
  }

  if(is_typedef)
    component.set(ID_is_type, true);

  if(is_mutable)
    component.set(ID_is_mutable, true);

  exprt &value = declarator.value();
  irept &initializers = declarator.member_initializers();

  if(is_method)
  {
    if(value.id() == ID_code && to_code(value).get_statement() == ID_cpp_delete)
    {
      value.make_nil();
      initializers.make_nil();
      component.set(ID_access, ID_noaccess);
    }

    if(value.id() == ID_code && to_code(value).get_statement() == ID_default)
    {
      // C++20 [class.spaceship]/2.1: a defaulted operator<=> declared
      // `auto' returns the common comparison type of its elements' results;
      // it is deduced when the body is generated
      // (defaulted_three_way_comparison), as for any deduced return type

      // C++11 [dcl.fct.def.default]: treat = default as having an
      // empty body so that member initialization is generated
      value = codet(ID_block);
      value.add_source_location() = declaration.source_location();
      // Mark this body as coming from an explicitly-defaulted special
      // member.  For a defaulted copy/move constructor, convert_function
      // uses this to generate the memberwise base/member copies lazily (at
      // conversion time, when the class is complete and the ctor is
      // actually being elaborated), per [dcl.fct.def.default] /
      // [class.copy.ctor]/14.
      value.set("#defaulted_function", true);

      // [class.dtor]/8: an =default destructor is a trivial-destructor
      // candidate.
      if(
        component.type().id() == ID_code &&
        to_code_type(component.type()).return_type().id() == ID_destructor)
        component.type().set("#is_implicit_dtor", true);

      // N5008 [dcl.fct.def.default]/5: a function explicitly defaulted on
      // its first declaration is not user-provided.  Recorded on the
      // function type (like #is_implicit_ctor) for [dcl.init.general]/9.1:
      // value-initialization zero-initializes the object first when the
      // default constructor is not user-provided.
      if(component.type().id() == ID_code)
        component.type().set("#explicitly_defaulted", true);
    }

    component.set(ID_is_inline, declaration.member_spec().is_inline());

    // the 'virtual' name of the function
    std::string virtual_name = id2string(component.get_base_name()) +
                               id2string(function_identifier(component.type()));

    if(has_const(method_qualifier))
      virtual_name += "$const";

    if(has_volatile(method_qualifier))
      virtual_name += "$volatile";

    if(to_code_type(component.type()).return_type().id() == ID_destructor)
      virtual_name = "@dtor";

    // The method may be virtual implicitly.
    std::set<irep_idt> virtual_bases;

    for(const auto &comp : components)
    {
      if(comp.get_bool(ID_is_virtual))
      {
        if(comp.get(ID_virtual_name) == virtual_name)
        {
          is_virtual = true;
          const code_typet &code_type = to_code_type(comp.type());
          DATA_INVARIANT(
            !code_type.parameters().empty(), "must have parameters");
          const typet &pointer_type = code_type.parameters()[0].type();
          DATA_INVARIANT(
            pointer_type.id() == ID_pointer, "this must be pointer");
          virtual_bases.insert(
            to_pointer_type(pointer_type).base_type().get(ID_identifier));
        }
      }
    }

    if(!is_virtual)
    {
      const bool is_definition = value.is_not_nil();
      typecheck_member_function(
        symbol, component, initializers, method_qualifier, value);
      note_source_order(component.get_name(), declaration, is_definition);

      // C++11 [dcl.constexpr]: a `constexpr` member function is
      // implicitly inline and may be evaluated at compile time; record it
      // so the constexpr function-call evaluator in
      // typecheck_side_effect_function_call recognizes it as a candidate
      // for compile-time folding (cpp_declarator_converter does the same
      // for non-member declarations).
      //
      // NOT for destructors: a C++20 `constexpr ~T()` ([dcl.constexpr]
      // allows it since P0784) is no value-producing fold candidate --
      // its effects are SIDE EFFECTS on the object (libc++ vector's
      // `constexpr ~_ConstructTransaction() { __v_.__end_ = __pos_; }`
      // commits the container's new size).
      if(
        declaration.storage_spec().is_constexpr() &&
        to_code_type(component.type()).return_type().id() != ID_destructor)
      {
        constexpr_functions.insert(component.get_name());
      }

      if(!value.is_nil() && !is_static)
      {
        error().source_location = cpp_name.source_location();
        error() << "no initialization allowed here" << eom;
        throw 0;
      }
    }
    else // virtual
    {
      component.type().set(ID_C_is_virtual, true);
      component.type().set(ID_C_virtual_name, virtual_name);

      // Check if it is a pure virtual method
      if(value.is_not_nil() && value.is_constant())
      {
        mp_integer i;
        to_integer(to_constant_expr(value), i);
        if(i != 0)
        {
          error().source_location = declarator.name().source_location();
          error() << "expected 0 to mark pure virtual method, got " << i << eom;
          throw 0;
        }
        component.set(ID_is_pure_virtual, true);
        value.make_nil();
      }

      const bool is_definition = value.is_not_nil();
      typecheck_member_function(
        symbol, component, initializers, method_qualifier, value);
      note_source_order(component.get_name(), declaration, is_definition);

      // get the virtual-table symbol type (created, with the class's own
      // virtual pointer or the embedding of the primary base's table, on
      // first use)
      const irep_idt vt_name = ensure_virtual_table(symbol, components);
      struct_typet &virtual_table =
        to_struct_type(symbol_table.get_writeable_ref(vt_name).type);

      component.set(ID_virtual_name, virtual_name);
      component.set(ID_is_virtual, is_virtual);

      // add an entry to the virtual table
      struct_typet::componentt vt_entry(
        id2string(vt_name) + "::" + virtual_name,
        pointer_type(component.type()));
      vt_entry.set_base_name(virtual_name);
      vt_entry.set_pretty_name(virtual_name);
      vt_entry.set(ID_access, ID_public);
      vt_entry.add_source_location() = symbol.location;
      virtual_table.components().push_back(vt_entry);

      // Itanium C++ ABI 2.5.3 (vcall offset): when the slot is entered
      // through a virtual base's table, the offset from that base subobject
      // to the class of the final overrider depends on the most derived
      // object; the thunk reads it from this field of the table it was
      // called through (set_virtual_base_offsets fills it in)
      struct_typet::componentt vcall_offset(
        id2string(vt_name) + "::@vcall_offset::" + virtual_name,
        pointer_diff_type());
      vcall_offset.set_base_name("@vcall_offset::" + virtual_name);
      vcall_offset.set_pretty_name("@vcall_offset::" + virtual_name);
      vcall_offset.set("#vcall_offset", virtual_name);
      vcall_offset.set(ID_access, ID_public);
      vcall_offset.add_source_location() = symbol.location;
      virtual_table.components().push_back(vcall_offset);

      // take care of overloading
      while(!virtual_bases.empty())
      {
        irep_idt virtual_base = *virtual_bases.begin();

        // a new function that does 'late casting' of the 'this' parameter
        symbolt func_symb{
          id2string(component.get_name()) + "::" + id2string(virtual_base),
          component.type(),
          symbol.mode};
        func_symb.base_name = component.get_base_name();
        func_symb.pretty_name = component.get_base_name();
        func_symb.module = module;
        func_symb.location = component.source_location();

        // change the type of the 'this' pointer
        code_typet &code_type = to_code_type(func_symb.type);
        code_typet::parametert &this_parameter = code_type.parameters().front();
        to_pointer_type(this_parameter.type())
          .base_type()
          .set(ID_identifier, virtual_base);

        // N5008 [class.virtual]/8-9: the overrider's return type may be
        // covariant with the overridden function's (D * for B *); called as
        // the final overrider of the base's function, its result is
        // converted to the base function's return type.  The thunk has the
        // base's signature, so that it fits the base's vtable slot, and its
        // body converts the result (build_this_adjusting_thunk_body).
        for(const auto &comp : components)
        {
          if(
            !comp.get_bool(ID_is_virtual) ||
            comp.get(ID_virtual_name) != virtual_name ||
            comp.type().id() != ID_code)
          {
            continue;
          }
          const code_typet &base_code = to_code_type(comp.type());
          if(
            base_code.parameters().empty() ||
            base_code.parameters()[0].type().id() != ID_pointer ||
            to_pointer_type(base_code.parameters()[0].type())
                .base_type()
                .get(ID_identifier) != virtual_base)
          {
            continue;
          }
          if(
            base_code.return_type().id() == ID_pointer &&
            code_type.return_type().id() == ID_pointer &&
            base_code.return_type() != code_type.return_type())
          {
            code_type.return_type() = base_code.return_type();
          }
          break;
        }

        // The thunk has the base's signature: a virtual destructor of a
        // class with virtual bases takes the hidden `@most_derived'
        // parameter (see add_this_to_method_type), which a call through
        // the vtable of a base WITHOUT virtual bases does not pass -- such
        // a call destroys the complete object, so the thunk passes `true'
        // (build_virtual_thunk_body).
        if(
          !code_type.parameters().empty() &&
          code_type.parameters().back().get_base_name() == "@most_derived")
        {
          const symbolt *base_symbol = symbol_table.lookup(virtual_base);
          std::list<irep_idt> base_vbases;
          if(base_symbol != nullptr && base_symbol->type.id() == ID_struct)
            get_virtual_bases(to_struct_type(base_symbol->type), base_vbases);
          if(base_vbases.empty())
            code_type.parameters().pop_back();
        }

        // create symbols for the parameters
        code_typet::parameterst &args = code_type.parameters();
        std::size_t i = 0;
        for(auto &arg : args)
        {
          irep_idt param_base_name = arg.get_base_name();

          if(param_base_name.empty())
            param_base_name = "arg" + std::to_string(i++);

          symbolt arg_symb{
            id2string(func_symb.name) + "::" + id2string(param_base_name),
            arg.type(),
            symbol.mode};
          arg_symb.base_name = param_base_name;
          arg_symb.pretty_name = param_base_name;
          arg_symb.location = func_symb.location;

          arg.set_identifier(arg_symb.name);
          // the thunk's body names the parameter by this identifier; a
          // parameter left without a base name was renamed when the
          // thunk's type was converted later (convert_parameter's
          // `#anon_arg'), so the call it makes forwarded an unset variable
          // (libc++'s `__clone(__base *)', declared with an unnamed
          // parameter: the clone of a copied std::function went to a
          // nondeterministic address)
          arg.set_base_name(param_base_name);

          // add the parameter to the symbol table
          const bool failed = !symbol_table.insert(std::move(arg_symb)).second;
          CHECK_RETURN(!failed);
        }

        // The body adjusts `this' from the base subobject to the derived
        // class and calls the overrider directly.  The adjustment is the
        // offset of the base subobject, which is final only once the class
        // has been laid out (base alignment padding, add_padding); the body
        // is built here from the current layout and rebuilt with the final
        // one in do_virtual_table.  Record what it needs.
        func_symb.type.set("#thunk_target", component.get_name());
        func_symb.type.set("#thunk_virtual_name", virtual_name);
        func_symb.type.set("#thunk_base", virtual_base);
        build_virtual_thunk_body(
          func_symb,
          component.get_name(),
          component.type(),
          virtual_base,
          to_struct_type(symbol_table.lookup_ref(symbol.name).type));

        // add this new function to the list of components

        struct_typet::componentt new_compo = component;
        new_compo.type() = func_symb.type;
        new_compo.set_name(func_symb.name);
        components.push_back(new_compo);

        // add the function to the symbol table
        {
          const bool failed = !symbol_table.insert(std::move(func_symb)).second;
          CHECK_RETURN(!failed);
        }

        put_compound_into_scope(new_compo);

        // next base
        virtual_bases.erase(virtual_bases.begin());
      }
    }
  }

  if(is_static && !is_method) // static non-method member
  {
    // add as global variable to symbol_table
    symbolt static_symbol{identifier, component.type(), symbol.mode};
    static_symbol.base_name = component.get_base_name();
    static_symbol.is_lvalue = true;
    static_symbol.is_static_lifetime = true;
    static_symbol.location = cpp_name.source_location();
    static_symbol.is_extern = true;

    if(declaration.storage_spec().is_constexpr())
    {
      // Don't mark _S_use_relocate/_S_nothrow_relocate as macros.
      // These constexpr functions are overridden with model bodies
      // in provide_stdlib_bodies(). Marking them as macros causes
      // their values to be inlined as nondet during goto conversion,
      // before the model bodies are available.
      const std::string bname = id2string(static_symbol.base_name);
      // N5008 [class.static.data]/4 + [dcl.constexpr]/1: a constexpr
      // static data member is implicitly inline and its in-class
      // declaration IS its definition.  A SCALAR one stays an `extern`
      // macro folded into its uses (unfolded initializers of scalars,
      // e.g. constexpr calls, must not become dynamic initialisation);
      // an ARRAY (or class-type) one is an object that must exist and be
      // statically initialised -- static_lifetime_init
      // skips macros, and left `extern` with the macro flag
      // (`static constexpr uint8_t sz[3] = {1, 8, 1};`, user-reported)
      // it was never initialised and every `A::sz[i]` read nondet.
      // A class-type member (`static constexpr P p = {.x = 3, .y = 4};')
      // is an object too: the macro substitution folds scalar reads only,
      // so `A::p.x' read nondet.
      const bool scalar_constant = static_symbol.type.id() != ID_array &&
                                   static_symbol.type.id() != ID_struct_tag &&
                                   static_symbol.type.id() != ID_union_tag;
      if(
        scalar_constant && bname != "_S_use_relocate" &&
        bname != "_S_nothrow_relocate")
        static_symbol.is_macro = true;
      if(!scalar_constant && value.is_not_nil())
        static_symbol.is_extern = false;
      // N5008 [dcl.constexpr]/6: constexpr declares the object const.  As
      // for namespace-scope objects (cpp_declarator_converter), give a
      // constexpr static member ARRAY const elements, otherwise a constant
      // expression over an element (`static_assert(S::arr[1])', libc++'s
      // `__find_exactly_one_checked::__matches') does not see a constant
      // object.
      if(static_symbol.type.id() == ID_array)
      {
        to_array_type(static_symbol.type)
          .element_type()
          .set(ID_C_constant, true);
        component.type() = static_symbol.type;
      }
      // likewise a class-type one: `if constexpr(choice<T>.strategy ==
      // ...)' reads a member of a constexpr static data member (template)
      // of class type, the MSVC STL's ranges::iter_move; it did not fold,
      // both branches were kept and the discarded return statement took
      // part in the return type deduction ([dcl.spec.auto.general]/10)
      else if(
        static_symbol.type.id() == ID_struct_tag ||
        static_symbol.type.id() == ID_union_tag)
      {
        static_symbol.type.set(ID_C_constant, true);
        component.type() = static_symbol.type;
      }
    }
    else if(declaration.member_spec().is_inline() && value.is_not_nil())
    {
      // N5008 [class.static.data]/4: an inline static data member's
      // in-class declaration is its definition.  Left `extern', the
      // initializer of `static inline const V iv[2] = {...}' was never run
      // (the dynamic-initialization pass skips extern symbols) and the
      // constructor-call code sat in the symbol's value, which the static
      // initializer then tried to assign (type mismatch in symex).
      static_symbol.is_extern = false;
    }

    // TODO: not sure about this: should be defined separately!
    dynamic_initializations.push_back(static_symbol.name);

    symbolt *new_symbol;
    if(symbol_table.move(static_symbol, new_symbol))
    {
      error().source_location = cpp_name.source_location();
      error() << "redeclaration of static member '" << static_symbol.base_name
              << "'" << eom;
      throw 0;
    }

    // Fold __safe_multiply::__c immediately after creation.
    // __c = uintmax_t(1) << (sizeof(intmax_t) * 4) = 2^32 on 64-bit.
    // Other static members (__a0, __a1, etc.) depend on __c and are
    // evaluated during type-checking, so __c must be available now.
    if(
      id2string(new_symbol->base_name) == "__c" &&
      id2string(new_symbol->name).find("__safe_multiply") != std::string::npos)
    {
      typet t = new_symbol->type;
      t.remove(ID_C_constant);
      new_symbol->value = from_integer(mp_integer(1) << 32, t);
      new_symbol->is_macro = true;
    }

    if(value.is_not_nil())
    {
      // auto type deduction for static constexpr auto members
      if(has_auto(new_symbol->type))
      {
        new_symbol->value.swap(value);
        typecheck_expr(new_symbol->value);

        // C++17: auto x{v} deduces to decltype(v), not
        // initializer_list<decltype(v)>. Unwrap single-element
        // brace-init-lists for auto deduction.
        typet deduced_type = new_symbol->value.type();
        if(
          new_symbol->value.id() == ID_initializer_list &&
          new_symbol->value.operands().size() == 1)
        {
          deduced_type = new_symbol->value.operands().front().type();
          new_symbol->value = new_symbol->value.operands().front();
        }

        cpp_convert_auto(new_symbol->type, deduced_type, get_message_handler());
        typecheck_type(new_symbol->type);
        implicit_typecast(new_symbol->value, new_symbol->type);
        // Update the component type to match
        component.type() = new_symbol->type;
      }
      else if(cpp_is_pod(new_symbol->type))
      {
        new_symbol->value.swap(value);
        {
          // Per [temp.deduct.general]/8 applied to class-member initializer
          // evaluation during class-template instantiation: treat
          // substitution failure as SFINAE rather than a user-visible
          // error.  Also suppress recursive `elaborate_class_template`
          // to prevent elaboration chains that would re-enter the
          // class currently being elaborated.
          bool old_suppress = suppress_elaborate;
          suppress_elaborate = true;

          try
          {
            sfinae_contextt sfinae_guard{*this};
            // N5008 [expr.const]/28.5, [class.static.data]/4: the initializer
            // of a constexpr (or const integral) static data member is a
            // constant expression, manifestly constant-evaluated -- a call to
            // a constexpr function in it (`static constexpr int t =
            // twice(21)', libc++ variant's `__common_trait({...})') is
            // folded only in a constant-expression context.
            constant_expression_contextt constant_expression_guard{*this};
            // For constexpr/const members during template instantiation,
            // resolve cpp_names in the value expression using the C++
            // type-checker. The C do_initializer can't resolve cpp_name
            // expressions like gcd<Y, X%Y>::value or Abs<N>::value.
            // Temporarily allow elaboration so that referenced templates
            // can be instantiated.
            // Use the C++ type-checker (which resolves cpp_names, evaluates
            // sizeof...(Pack) from pack_size_map per [temp.variadic]/10, etc.)
            // whenever a template substitution is active.  A multi-element
            // parameter pack populates only pack_args_map/pack_size_map (build
            // records a scalar type_map entry only for single-element packs),
            // so checking type_map/expr_map alone misses packs and falls back
            // to the C type-checker, which mis-handles `sizeof...(T)` as
            // `sizeof(T)`.
            // Also use it whenever the initializer still CONTAINS a cpp_name
            // -- e.g. `static const bool value = type::value;` reading a
            // class-local typedef (the __is_swappable shape) in a
            // NON-template class.  N5008 [basic.scope.class]: the
            // initializer is type-checked in the scope of the class, so
            // earlier-declared member names must resolve; the C type-checker
            // cannot resolve a cpp_name and would silently leave the
            // member's value unresolved (read as nondet downstream).
            std::function<bool(const irept &)> contains_cpp_name =
              [&](const irept &n) -> bool
            {
              if(n.id() == ID_cpp_name)
                return true;
              for(const auto &s : n.get_sub())
                if(contains_cpp_name(s))
                  return true;
              for(const auto &ns : n.get_named_sub())
                if(contains_cpp_name(ns.second))
                  return true;
              return false;
            };
            bool use_cpp_typecheck = new_symbol->value.is_not_nil() &&
                                     (!template_map.expr_map.empty() ||
                                      !template_map.type_map.empty() ||
                                      !template_map.pack_args_map.empty() ||
                                      !template_map.pack_size_map.empty() ||
                                      contains_cpp_name(new_symbol->value));
            if(use_cpp_typecheck)
            {
              bool saved_force = force_elaborate;
              force_elaborate = true;
              // N5008 [basic.scope.class]: the initializer is in the scope
              // of the class -- unqualified lookup must find the class's own
              // earlier-declared members (e.g. `static const bool value =
              // type::value;` reading a class-local typedef, the
              // __is_swappable shape).  Enter the class scope for the
              // duration.
              {
                cpp_save_scopet init_scope_guard(cpp_scopes);
                if(
                  cpp_scopes.id_map.find(symbol.name) !=
                  cpp_scopes.id_map.end())
                  cpp_scopes.go_to(*cpp_scopes.id_map[symbol.name]);
                // N5008 [temp.variadic]/9: a pack expansion in the
                // initializer (`count({sizeof(Ts)...})', libc++ variant's
                // `__common_trait({__trait<_Types, ...>...})') produces one
                // element per pack element -- as convert_function does for a
                // function body; left unexpanded, the braced list collapsed
                // to its FIRST element (a wrong value).
                template_map.expand_call_argument_packs(
                  static_cast<irept &>(new_symbol->value));
                typecheck_expr(new_symbol->value);
              }
              force_elaborate = saved_force;
              // a constexpr or const static member's value, constant-
              // initialized (see discard_constant_comma_operands)
              discard_constant_comma_operands(new_symbol->value);
              // A braced initializer of an aggregate goes through the
              // shared do_initializer, which handles nested braces and the
              // GNU `[i] = v' / `.m = v' designators; an implicit typecast
              // of the list threw (`static constexpr uint8_t sz[D_COUNT] =
              // {[D_U64] = 8, ...}' with enumerator indices, user-reported
              // Issue 3; `static constexpr std::array<int, 3> a = {1, 2,
              // 3};'), the catch below swallowed it and the member stayed
              // uninitialised.
              if(
                new_symbol->value.id() == ID_initializer_list &&
                (new_symbol->type.id() == ID_array ||
                 new_symbol->type.id() == ID_struct_tag ||
                 new_symbol->type.id() == ID_union_tag))
              {
                do_initializer(new_symbol->value, new_symbol->type, true);
              }
              else
                implicit_typecast(new_symbol->value, new_symbol->type);
              simplify(new_symbol->value, *this);
            }
            else
            {
              c_typecheck_baset::do_initializer(*new_symbol);
            }
            // N5008 [dcl.array]/7: an array of unknown bound takes its bound
            // from the initializer, also as the type of the member
            // (`static constexpr bool _Bools[] = {is_same_v<_First, _Ty>,
            // is_same_v<_Rest, _Ty>...}', the MSVC STL's
            // _Meta_find_unique_index_)
            if(
              new_symbol->type.id() == ID_array &&
              to_array_type(new_symbol->type).size().is_nil() &&
              new_symbol->value.type().id() == ID_array &&
              to_array_type(new_symbol->value.type()).size().is_not_nil())
            {
              to_array_type(new_symbol->type).size() =
                to_array_type(new_symbol->value.type()).size();
            }
            if(
              component.type().id() == ID_array &&
              to_array_type(component.type()).size().is_nil() &&
              new_symbol->type.id() == ID_array &&
              to_array_type(new_symbol->type).size().is_not_nil())
            {
              to_array_type(component.type()).size() =
                to_array_type(new_symbol->type).size();
            }
          }
          catch(...)
          {
            // The initializer is lost or left raw: every read of the member
            // is nondet from here on (the round-149 enumerator-designator
            // shape hid behind exactly this silence).  A member of a class
            // template being elaborated may legitimately fail here
            // (SFINAE-like, retried at its use); everything else is worth
            // a word.
            if(template_map.type_map.empty() && template_map.expr_map.empty())
            {
              warning().source_location = new_symbol->location;
              warning() << "C++ front-end could not type-check the "
                        << "initializer of static member '"
                        << new_symbol->base_name << "'; reads of it are nondet"
                        << eom;
            }
            if(new_symbol->is_macro)
            {
              new_symbol->value.visit_pre(
                [this](exprt &e)
                {
                  if(e.id() == ID_symbol)
                  {
                    exprt v =
                      template_map.lookup(to_symbol_expr(e).get_identifier());
                    if(v.is_not_nil())
                      e = v;
                  }
                });
            }
          }

          suppress_elaborate = old_suppress;

          // N5008 [basic.scope.class]: the initializer must resolve the
          // class's earlier-declared member names.  Here, mid-elaboration, a
          // reference to a sibling member (e.g. `static const bool value =
          // type::value;` reading a class-local typedef -- the
          // __is_swappable shape) may not yet resolve; if the value still
          // contains an unresolved cpp_name, queue it for re-type-checking
          // once the class is complete (typecheck_compound_body drains the
          // queue) instead of leaving a silent raw cpp_name that reads as
          // nondet downstream.
          {
            std::function<bool(const irept &)> has_cpp_name =
              [&](const irept &n) -> bool
            {
              if(n.id() == ID_cpp_name)
                return true;
              for(const auto &s : n.get_sub())
                if(has_cpp_name(s))
                  return true;
              for(const auto &ns : n.get_named_sub())
                if(has_cpp_name(ns.second))
                  return true;
              return false;
            };
            if(
              new_symbol->value.is_not_nil() && has_cpp_name(new_symbol->value))
            {
              deferred_static_initializers.emplace_back(
                new_symbol->name, symbol.name);
            }
          }

          if(
            !new_symbol->is_macro && new_symbol->type.get_bool(ID_C_constant) &&
            (new_symbol->type.id() == ID_signedbv ||
             new_symbol->type.id() == ID_unsignedbv ||
             new_symbol->type.id() == ID_bool ||
             new_symbol->type.id() == ID_c_bool ||
             new_symbol->type.id() == ID_c_enum_tag))
          {
            simplify(new_symbol->value, *this);
            if(new_symbol->value.is_constant())
              new_symbol->is_macro = true;
          }
        }
      }
      else
      {
        // The constructor call must name a TYPED object: with a typeless
        // symbol the generated `this' pointer has a nil type, which the
        // solver rejects once the object is really initialised
        // (static_and_dynamic_initialization runs this code for a
        // constexpr class-type member, `static constexpr Q q{11};').
        symbol_exprt symexpr = cpp_symbol_expr(*new_symbol);

        if(
          value.id() == ID_initializer_list &&
          new_symbol->type.id() == ID_array)
        {
          // N5008 [dcl.init.aggr]/4: an ARRAY of class type is initialised
          // element by element from the braced list -- the same path a
          // namespace-scope `V vs[2] = {V(1, 2), V(3, 4)};' takes.  Handing
          // the list to cpp_constructor as ONE operand made it a single
          // N-argument constructor call ("found no match for symbol 'V'",
          // user-reported Issue 12).
          new_symbol->value = value;
          convert_initializer(*new_symbol);
        }
        else
        {
          exprt::operandst ops;
          ops.push_back(value);
          auto defcode = cpp_constructor(source_locationt(), symexpr, ops);
          CHECK_RETURN(defcode.has_value());

          new_symbol->value.swap(defcode.value());
        }
      }
    }
  }

  // array members must have fixed size
  check_fixed_size_array(component.type());

  // C++11: store default member initializer on the component
  if(!is_method && !is_static && value.is_not_nil() && value.id() != ID_code)
  {
    exprt default_value = value;
    // N5008 [class.mem]/[temp.inst]: the default member initializer (NSDMI) may
    // reference the enclosing template's parameters (e.g. `int t = B ? 1 : 2;`
    // with a non-type parameter B).  It is stored unparsed and type-checked
    // later, when the implicit constructor is generated -- by which time the
    // instance's template parameter bindings are no longer in scope, leaving
    // the parameter unresolved (wrong value, or a type-check failure when the
    // specialization is instantiated in a function body).  When instantiating
    // (template parameters are currently bound), type-check the NSDMI now so
    // its parameter references are resolved; a plain constant like `B ? 1 : 2`
    // folds to its value.  On any failure fall back to the unparsed form (the
    // constructor path type-checks it as before).  For a non-instantiation
    // compound the map is empty and the initializer is stored as written.
    if(!template_map.type_map.empty() || !template_map.expr_map.empty())
    {
      // Suppress diagnostics: this is a speculative early type-check purely to
      // resolve template parameters; on any failure we fall back to the
      // unparsed initializer (the constructor path type-checks it as before).
      sfinae_contextt sfinae_guard{*this};
      try
      {
        typecheck_expr(default_value);
      }
      catch(...)
      {
        default_value = value;
      }
    }
    component.add(ID_C_default_value, default_value);
  }

  // N5008 [over.match.best.general]/2.6 with [temp.constr.order]: two member
  // functions with the same signature, one deleted and unconstrained and the
  // other with a (trailing) requires-clause (libstdc++'s C++20 std::pair:
  // `pair &operator=(const pair &) = delete;' next to `constexpr pair
  // &operator=(const pair &) requires(_S_assignable<...>())'), are both
  // viable for a call; the constrained one is more constrained and wins
  // whenever its constraints hold.  Should they not hold, the call selects
  // the deleted one and the program is ill-formed ([dcl.fct.def.delete]/2)
  // -- so for a well-formed program the deleted twin is never the choice.
  // Two components of the same name cannot be told apart by look-up (the
  // first, deleted one was found: "operator= is not accessible"), so keep
  // the constrained one only.
  if(is_method)
  {
    const bool this_deleted =
      component.get(ID_access) == ID_noaccess && value.is_nil();
    const bool this_constrained = component.get_bool("#constrained");
    for(auto it = components.begin(); it != components.end(); ++it)
    {
      if(
        it->get_name() != component.get_name() ||
        it->type() != component.type())
        continue;
      const bool other_deleted =
        it->get(ID_access) == ID_noaccess && !it->get_bool("#constrained");
      if(this_constrained && other_deleted)
      {
        components.erase(it);
        break;
      }
      if(this_deleted && it->get_bool("#constrained"))
        return; // the constrained twin, declared first, stays
    }
  }

  put_compound_into_scope(component);

  components.push_back(component);
}

/// check that an array has fixed size
void cpp_typecheckt::check_fixed_size_array(typet &type)
{
  if(type.id() == ID_array)
  {
    array_typet &array_type = to_array_type(type);

    if(array_type.size().is_not_nil())
    {
      if(array_type.size().id() == ID_symbol)
      {
        const symbol_exprt &s = to_symbol_expr(array_type.size());
        const symbolt &symbol = lookup(s.identifier());

        if(
          cpp_is_pod(symbol.type) &&
          (symbol.type.get_bool(ID_C_constant) || symbol.is_macro))
          array_type.size() = symbol.value;
      }

      make_constant_index(array_type.size());
    }

    // recursive call for multi-dimensional arrays
    check_fixed_size_array(array_type.element_type());
  }
}

void cpp_typecheckt::put_compound_into_scope(
  const struct_union_typet::componentt &compound)
{
  const irep_idt &base_name = compound.get_base_name();
  const irep_idt &name = compound.get_name();

  // nothing to do if no base_name (e.g., an anonymous bitfield)
  if(base_name.empty())
    return;

  if(compound.type().id() == ID_code)
  {
    // put the symbol into scope
    cpp_idt &id = cpp_scopes.current_scope().insert(base_name);
    id.id_class = compound.get_bool(ID_is_type) ? cpp_idt::id_classt::TYPEDEF
                                                : cpp_idt::id_classt::SYMBOL;
    id.identifier = name;
    id.class_identifier = cpp_scopes.current_scope().identifier;
    id.is_member = true;
    id.is_constructor =
      to_code_type(compound.type()).return_type().id() == ID_constructor;
    id.is_method = true;
    id.is_static_member = compound.get_bool(ID_is_static);

    // create function block-scope in the scope
    cpp_idt &id_block = cpp_scopes.current_scope().insert(
      irep_idt(std::string("$block:") + base_name.c_str()));

    id_block.id_class = cpp_idt::id_classt::BLOCK_SCOPE;
    id_block.identifier = name;
    id_block.class_identifier = cpp_scopes.current_scope().identifier;
    id_block.is_method = true;
    id_block.is_static_member = compound.get_bool(ID_is_static);

    id_block.is_scope = true;
    id_block.prefix = compound.get_string(ID_prefix);
    cpp_scopes.id_map[id.identifier] = &id_block;
  }
  else
  {
    // check if it's already there
    const auto id_set =
      cpp_scopes.current_scope().lookup(base_name, cpp_scopet::SCOPE_ONLY);

    for(const auto &id_it : id_set)
    {
      const cpp_idt &id = *id_it;

      // the name is already in the scope
      // this is ok if they belong to different categories
      if(!id.is_class() && !id.is_enum())
      {
        error().source_location = compound.source_location();
        error() << "'" << base_name << "' already in compound scope" << eom;
        throw 0;
      }
    }

    // put into the scope
    cpp_idt &id = cpp_scopes.current_scope().insert(base_name);
    id.id_class = compound.get_bool(ID_is_type) ? cpp_idt::id_classt::TYPEDEF
                                                : cpp_idt::id_classt::SYMBOL;
    id.identifier = name;
    id.class_identifier = cpp_scopes.current_scope().identifier;
    id.is_member = true;
    id.is_method = false;
    id.is_static_member = compound.get_bool(ID_is_static);
  }
}

void cpp_typecheckt::typecheck_friend_declaration(
  symbolt &symbol,
  cpp_declarationt &declaration)
{
  // A friend of a class can be a function/method,
  // or a struct/class/union type.

  if(declaration.is_template())
  {
    // Friend template class declaration: grant access to all
    // instantiations of the named template.
    if(declaration.declarators().empty())
    {
      typet &ftype = declaration.type();
      if(ftype.id() == ID_struct || ftype.id() == ID_union)
      {
        cpp_save_scopet saved_scope(cpp_scopes);
        cpp_scopes.go_to_global_scope();
        typecheck_type(ftype);
        symbol.type.add(ID_C_friends).move_to_sub(ftype);
      }
      return;
    }

    // N5008 [class.friend]/1 + [dcl.meaning.general]/2.3: a friend FUNCTION
    // TEMPLATE defined inside the class is a member of the innermost
    // enclosing namespace.  These declarations were silently DISCARDED
    // (only the friend-class-template case above was handled), so e.g.
    // libc++'s range-adaptor hidden friend
    //   template<viewable_range V, RangeAdaptorClosure C>
    //   friend auto operator|(V&&, C)
    // never existed and `arr | views::take(3)` fell back to arithmetic
    // conversion.  Convert it as a namespace-scope template.  (A true
    // hidden friend is only found by ADL; registering it in the
    // enclosing namespace over-approximates visibility, matching how
    // non-template friends are handled by the declarator converter.)
    // N5008 [dcl.meaning.general]/2 + [temp.friend]/1: a friend function
    // template declared with a QUALIFIED name refers to a template
    // previously declared in the named namespace and introduces NO new
    // name.  libstdc++'s match_results (privately derived from
    // vector<sub_match>) befriends
    //   template<class _Bp, class _Ap, class _Cp, class _Rp>
    //   friend bool __detail::__regex_algo_impl(_Bp, _Bp,
    //     match_results<_Bp, _Ap>&, const basic_regex<_Cp, _Rp>&, ...);
    // whose body binds `_Unchecked& __res = __m` (base& from derived&).
    // The unqualified path below looked the name up in the INNERMOST
    // enclosing namespace (std::__cxx11), found nothing, recorded no
    // friend, and the derived-to-base binding was rejected as
    // inaccessible ("bad reference initializer") -- every
    // std::regex_match body was silently dropped and regex_match()
    // became a havoc stub.  Resolve the qualifier to its scope and
    // record the signature-equivalent template found there.
    if(
      declaration.declarators().size() == 1 &&
      declaration.declarators().front().name().is_qualified())
    {
      const cpp_namet &friend_name = declaration.declarators().front().name();
      cpp_save_scopet saved_scope(cpp_scopes);
      cpp_typecheck_resolvet cpp_typecheck_resolve(*this);
      irep_idt fbase;
      cpp_template_args_non_tct fargs_unused;
      cpp_scopet *target_scope = nullptr;
      try
      {
        target_scope = &cpp_typecheck_resolve.resolve_scope(
          friend_name, fbase, fargs_unused);
      }
      catch(int)
      {
        target_scope = nullptr;
      }
      if(target_scope != nullptr)
      {
        // Candidates: the scope's function templates of that name with
        // the same template-parameter and function-parameter counts.
        // The friend spells types from the CLASS's scope
        // (`__detail::_RegexExecutorPolicy`) where the definition, in
        // its own namespace, writes them unqualified, so the textual
        // signature comparison can fail on spelling alone; when the
        // arity match is UNIQUE it is the referred-to template
        // ([dcl.meaning.general]/2.2 -- a qualified friend names an existing
        // entity).  Several arity-equal overloads fall back to the
        // spelling-normalised signature equivalence.
        const auto count_params = [](const cpp_declarationt &d) -> std::size_t
        {
          const irept &ps = d.declarators().front().type().find(ID_parameters);
          return ps.get_sub().size();
        };
        const std::size_t friend_tparams =
          declaration.template_type().template_parameters().size();
        const std::size_t friend_params = count_params(declaration);
        std::vector<const symbolt *> arity_matches;
        for(const auto *id_ptr :
            target_scope->lookup(fbase, cpp_scopet::SCOPE_ONLY))
        {
          const symbolt *cand = symbol_table.lookup(id_ptr->identifier);
          if(
            cand == nullptr || !cand->type.get_bool(ID_is_template) ||
            cand->type.id() != ID_cpp_declaration)
            continue;
          const cpp_declarationt &cand_decl = to_cpp_declaration(cand->type);
          if(
            cand_decl.declarators().size() != 1 ||
            cand_decl.template_type().template_parameters().size() !=
              friend_tparams ||
            count_params(cand_decl) != friend_params)
            continue;
          arity_matches.push_back(cand);
        }
        const symbolt *befriended = nullptr;
        if(arity_matches.size() == 1)
          befriended = arity_matches.front();
        else
        {
          for(const symbolt *cand : arity_matches)
          {
            if(function_template_signatures_equivalent(
                 declaration, to_cpp_declaration(cand->type)))
            {
              befriended = cand;
              break;
            }
          }
        }
        if(befriended != nullptr)
        {
          irept friend_entry;
          friend_entry.set(ID_identifier, befriended->name);
          symbol.type.add(ID_C_friends).move_to_sub(friend_entry);
        }
      }
      return;
    }

    {
      cpp_save_scopet saved_scope(cpp_scopes);
      // The friend's NAME belongs to the innermost enclosing NAMESPACE
      // ([dcl.meaning.general]/2.3), so convert it there.
      cpp_scopet *scope = &cpp_scopes.current_scope();
      cpp_scopet *class_scope = nullptr;
      while(scope->id_class == cpp_idt::id_classt::CLASS ||
            scope->id_class == cpp_idt::id_classt::BLOCK_SCOPE ||
            scope->id_class == cpp_idt::id_classt::TEMPLATE_SCOPE)
      {
        if(
          class_scope == nullptr &&
          scope->id_class == cpp_idt::id_classt::CLASS)
        {
          class_scope = scope;
        }
        scope = &scope->get_parent();
      }
      // N5008 [class.friend]/1 + [basic.scope.temp]/2, [basic.scope.class]/1:
      // while the friend's name is a namespace member, its DECLARATION appears
      // in the class and is looked up there -- the enclosing (member) class
      // template's parameters and the class's member types are visible to it.
      // See libc++'s take_view::__sentinel
      //   template <bool _OtherConst = _Const>
      //   friend bool operator==(_Iter<_OtherConst>, __sentinel);
      // whose default template argument names the enclosing member class
      // template's own parameter `_Const`, and whose parameter type names
      // the member alias `_Iter`.  Converting at namespace scope alone
      // left both unresolvable; the resulting exception escaped the
      // enclosing instantiation and silently dropped the caller's body.
      // Make the class scope visible for lookup during the conversion
      // (secondary scopes are exactly this: additional lookup scopes
      // that do not affect naming).
      // The map active here binds the enclosing template's parameters,
      // and it is restored before the friend is instantiated at a call
      // site.  A DEFAULT TEMPLATE ARGUMENT that names one of them would
      // then be an unevaluatable dependent expression (leaving the
      // friend with no viable specialisation), so substitute the bound
      // argument now, while it is still bound; only the friend's own
      // parameters stay dependent.
      if(!instantiation_stack.empty())
      {
        const auto short_of = [](const irep_idt &id) -> std::string
        {
          const std::string t = id2string(id);
          const auto q = t.rfind("::");
          return q != std::string::npos ? t.substr(q + 2) : t;
        };
        for(auto &param : declaration.template_type().template_parameters())
        {
          if(param.id() != ID_cpp_declaration)
            continue;
          auto &pdecl = static_cast<cpp_declarationt &>(
            static_cast<exprt &>(static_cast<irept &>(param)));
          for(auto &pd : pdecl.declarators())
          {
            exprt &dflt = static_cast<exprt &>(pd.add(ID_value));
            if(
              dflt.id() != ID_cpp_name || dflt.get_sub().size() != 1 ||
              dflt.get_sub().front().id() != ID_name)
              continue;
            const std::string want =
              id2string(dflt.get_sub().front().get(ID_identifier));
            bool done = false;
            for(const auto &ee : template_map.expr_map)
            {
              if(short_of(ee.first) != want || ee.second.is_nil())
                continue;
              dflt = ee.second;
              done = true;
              break;
            }
            if(done)
              continue;
            for(const auto &te : template_map.type_map)
            {
              if(short_of(te.first) != want || te.second.is_nil())
                continue;
              exprt as_type{ID_type};
              as_type.type() = te.second;
              dflt = as_type;
              break;
            }
          }
        }

        // N5008 [basic.scope.temp]/2 + [temp.friend]/1: the friend's
        // REQUIRES-CLAUSE is also part of its declaration and is looked
        // up in the class -- libc++'s __range_adaptor_closure constrains
        // its hidden friend operator| with
        //   requires same_as<_Tp, remove_cvref_t<_Closure>>
        // where _Tp is the ENCLOSING class template's parameter.  The
        // clause is resolved when the hoisted friend is instantiated at
        // a call site, where the enclosing map has been restored -- so,
        // as for the defaults above, substitute the bound argument now.
        // Only bare cpp_names naming an enclosing parameter are
        // replaced; the friend's own parameters stay dependent.  The same
        // holds for the TYPES of its own template parameters (`template
        // <class It2, enable_if_t<same_v<It, It2>, int> = 0>', the MSVC
        // STL reverse_iterator's _Verify_range).
        // [temp.local]/7 shadowing: a name that is the FRIEND's own
        // template parameter refers to that parameter, not to the
        // enclosing template's -- do not substitute it even when an
        // enclosing binding shares the short name (libc++ <tuple>
        // reuses _Ip/_Tp for the friend `get`).
        std::set<std::string> own_param_names;
        for(const auto &param :
            declaration.template_type().template_parameters())
        {
          if(param.id() != ID_cpp_declaration)
            continue;
          const auto &pdecl2 = static_cast<const cpp_declarationt &>(
            static_cast<const exprt &>(static_cast<const irept &>(param)));
          for(const auto &pd2 : pdecl2.declarators())
          {
            if(pd2.name().is_simple_name())
              own_param_names.insert(id2string(pd2.name().get_base_name()));
          }
        }
        // returns true when `node` was a bare cpp_name naming a bound
        // enclosing parameter and was replaced in place
        std::function<bool(irept &)> subst_enclosing = [&](irept &node) -> bool
        {
          if(
            node.id() == ID_cpp_name && node.get_sub().size() == 1 &&
            node.get_sub().front().id() == ID_name)
          {
            const std::string want =
              id2string(node.get_sub().front().get(ID_identifier));
            if(own_param_names.count(want) != 0)
              return false;
            for(const auto &ee : template_map.expr_map)
            {
              if(short_of(ee.first) != want || ee.second.is_nil())
                continue;
              node = ee.second;
              return true;
            }
            for(const auto &te : template_map.type_map)
            {
              if(short_of(te.first) != want || te.second.is_nil())
                continue;
              // splice the raw type: the constraint-satisfaction
              // walker substitutes parameter names the same way and
              // its evaluator accepts typet nodes in place of a
              // cpp_name
              node = te.second;
              return true;
            }
            return false;
          }
          for(auto &child : node.get_sub())
            subst_enclosing(child);
          for(auto &named : node.get_named_sub())
            subst_enclosing(named.second);
          return false;
        };
        if(declaration.template_type().find(ID_C_requires_clause).is_not_nil())
        {
          subst_enclosing(
            declaration.template_type().add(ID_C_requires_clause));
        }
        for(auto &param : declaration.template_type().template_parameters())
        {
          if(param.id() != ID_cpp_declaration)
            continue;
          auto &pdecl = static_cast<cpp_declarationt &>(
            static_cast<exprt &>(static_cast<irept &>(param)));
          if(!pdecl.get_bool(ID_is_type))
            subst_enclosing(pdecl.type());
        }

        // N5008 [temp.local]/1 + [class.pre]/2: within the class
        // template's scope its own name is the INJECTED-CLASS-NAME and
        // is equivalent to the name followed by its template arguments
        // -- here, the arguments of the instantiation being converted.
        // A hoisted friend's PARAMETER written as the bare class name
        // (libc++'s hidden friend
        //   template<class _View> friend auto operator|(_View&&,
        //     __range_adaptor_closure_t __closure)
        // shape, our range-adaptor kernels) would otherwise be
        // re-resolved AFTER hoisting, at namespace scope, where the
        // bare name is the class TEMPLATE needing arguments -- the
        // friend then has no viable specialisation and `arr | take(3)`
        // falls back to a bogus arithmetic conversion.  Substitute the
        // bare name with this instantiation's struct_tag in the
        // friend's declarator types now.  The friend's own template
        // parameters shadow ([temp.local]/7) and are skipped via the
        // same own-parameter check as for defaults and the
        // requires-clause.
        {
          std::set<std::string> own_param_names2;
          for(const auto &param :
              declaration.template_type().template_parameters())
          {
            if(param.id() != ID_cpp_declaration)
              continue;
            const auto &pdecl2 = static_cast<const cpp_declarationt &>(
              static_cast<const exprt &>(static_cast<const irept &>(param)));
            for(const auto &pd2 : pdecl2.declarators())
            {
              if(pd2.name().is_simple_name())
                own_param_names2.insert(id2string(pd2.name().get_base_name()));
            }
          }
          const std::string class_base = id2string(symbol.base_name);
          struct_tag_typet self_tag{symbol.name};
          std::function<void(irept &)> subst_self = [&](irept &node)
          {
            if(
              node.id() == ID_cpp_name && node.get_sub().size() == 1 &&
              node.get_sub().front().id() == ID_name &&
              id2string(node.get_sub().front().get(ID_identifier)) ==
                class_base &&
              own_param_names2.count(class_base) == 0)
            {
              node = self_tag;
              return;
            }
            for(auto &child : node.get_sub())
              subst_self(child);
            for(auto &named : node.get_named_sub())
              subst_self(named.second);
          };
          for(auto &d : declaration.declarators())
            subst_self(d.type());
          subst_self(declaration.type());
        }

        // N5008 [basic.scope.temp]/2, [temp.friend]/1: the friend's declared
        // types -- its return type and parameter types -- are looked up in the
        // class, too; an enclosing template parameter they name (libstdc++ 16's
        // __normal_iterator: `friend __synth3way_t<_Iterator, _Iter>
        // operator<=>(...)' with _Iterator the class's parameter) is
        // substituted now, as for the defaults and the requires-clause above.
        // Declarator names are not types and are left alone.
        {
          std::function<void(irept &)> subst_in_types = [&](irept &node)
          {
            if(subst_enclosing(node))
              return;
            for(auto &child : node.get_sub())
              subst_in_types(child);
            for(auto &named : node.get_named_sub())
            {
              if(named.first != ID_name)
                subst_in_types(named.second);
            }
          };
          for(auto &d : declaration.declarators())
            subst_in_types(d.type());
          subst_in_types(declaration.type());
        }
      }
      cpp_scopes.go_to(*scope);
      // N5008 [class.friend]/1 + [basic.scope.temp]/2, [basic.scope.class]/1:
      // the class scope stays attached as a secondary LOOKUP scope (it does not
      // affect naming), because the friend's declaration -- and later its body,
      // instantiated from a call site -- must be looked up in the class.
      // Restricted to a friend declared in a NESTED class: that is the shape
      // whose members and enclosing template parameters are otherwise
      // unreachable from the namespace (libc++'s take_view::__sentinel), and it
      // keeps the members of top-level class templates out of namespace lookup.
      if(class_scope != nullptr)
      {
        const cpp_scopet *outer = &class_scope->get_parent();
        bool nested = false;
        while(!outer->is_global_scope())
        {
          if(outer->id_class == cpp_idt::id_classt::CLASS)
          {
            nested = true;
            break;
          }
          outer = &outer->get_parent();
        }
        if(nested)
          scope->add_secondary_scope(*class_scope);
      }
      // the templates of that name before the conversion: a template the
      // conversion ADDS is the one this friend declaration introduced
      std::set<irep_idt> templates_before;
      irep_idt friend_base;
      if(declaration.declarators().size() == 1)
      {
        friend_base = declaration.declarators().front().name().get_base_name();
        for(const auto *id_ptr : cpp_scopes.current_scope().lookup(
              friend_base, cpp_scopet::SCOPE_ONLY))
        {
          templates_before.insert(id_ptr->identifier);
        }
      }
      convert_template_declaration(declaration);

      // N5008 [class.friend]/1 + [temp.friend]/1: the befriended
      // function TEMPLATE (and thereby its specializations) must be
      // recorded, or the definition's body -- instantiated when a
      // call is resolved -- fails the member access check (libc++
      // <tuple>: the in-class friend `get` reads the private
      // __base_).  convert_template_declaration does not hand the
      // symbol back; find the (possibly signature-unified, see
      // convert_function_template) template by scanning the scope for
      // a signature-equivalent declaration.
      if(declaration.declarators().size() == 1)
      {
        const irep_idt fbase =
          declaration.declarators().front().name().get_base_name();
        const auto id_set =
          cpp_scopes.current_scope().lookup(fbase, cpp_scopet::SCOPE_ONLY);
        for(const auto *id_ptr : id_set)
        {
          const symbolt *cand = symbol_table.lookup(id_ptr->identifier);
          if(
            cand == nullptr || !cand->type.get_bool(ID_is_template) ||
            cand->type.id() != ID_cpp_declaration)
            continue;
          const cpp_declarationt &cand_decl = to_cpp_declaration(cand->type);
          if(
            cand_decl.declarators().size() != 1 ||
            !function_template_signatures_equivalent(declaration, cand_decl))
            continue;
          irept friend_entry;
          friend_entry.set(ID_identifier, cand->name);
          symbol.type.add(ID_C_friends).move_to_sub(friend_entry);
          // a friend template first declared in a class (see below) is
          // also declared by each further instance of a class template
          if(cand->type.find(ID_C_hidden_friend_of).is_not_nil())
          {
            irept entry{ID_symbol};
            entry.set(ID_identifier, symbol.name);
            symbol_table.get_writeable_ref(cand->name)
              .type.add(ID_C_hidden_friend_of)
              .move_to_sub(entry);
          }
          break;
        }
      }
      // [temp.friend]/1: a friend declaration that introduces the template
      // (no previous declaration) befriends it as well.  Its declarators
      // were consumed by the conversion, so the scan above did not run, and
      // the later definition's body was denied access (`template <class F>
      // friend int peek(const loc &);' defined after the class, the shape
      // of libstdc++'s __try_use_facet in locale)
      else if(!friend_base.empty())
      {
        std::vector<irep_idt> added;
        for(const auto *id_ptr : cpp_scopes.current_scope().lookup(
              friend_base, cpp_scopet::SCOPE_ONLY))
        {
          const symbolt *cand = symbol_table.lookup(id_ptr->identifier);
          if(
            cand != nullptr && cand->type.get_bool(ID_is_template) &&
            templates_before.count(id_ptr->identifier) == 0)
          {
            added.push_back(cand->name);
          }
        }
        if(added.size() == 1)
        {
          irept friend_entry;
          friend_entry.set(ID_identifier, added.front());
          symbol.type.add(ID_C_friends).move_to_sub(friend_entry);
        }
        // N5008 [dcl.meaning.general]/2, [basic.lookup.argdep]/4.2: a friend
        // function first declared in a class is not found by ordinary
        // lookup, only by argument-dependent lookup with that class among
        // the associated classes (cpp_typecheck_resolvet::resolve, which
        // filters on this mark)
        for(const auto &id : added)
        {
          irept entry{ID_symbol};
          entry.set(ID_identifier, symbol.name);
          symbol_table.get_writeable_ref(id)
            .type.add(ID_C_hidden_friend_of)
            .move_to_sub(entry);
        }
      }
    }
    return;
  }

  // N5008 [class.friend]/3: a friend-type-specifier-list; a pack expansion
  // stands for one friend-type-specifier per element of the pack, and an
  // element that does not designate a class type is ignored
  if(declaration.find("#friend_types").is_not_nil())
  {
    std::vector<typet> friends;
    for(const auto &entry : declaration.find("#friend_types").get_sub())
    {
      typet ftype = static_cast<const typet &>(entry);
      if(ftype.get_bool(ID_ellipsis))
      {
        ftype.remove(ID_ellipsis);
        const std::vector<typet> *pack =
          template_map.function_parameter_pack(ftype);
        if(pack == nullptr)
        {
          // not instantiated yet: the template's own pattern
          continue;
        }
        for(const auto &element : *pack)
          friends.push_back(element);
      }
      else
      {
        // [temp.inst]/2, see below
        const bool old_skip = skip_typechecking_elaborate;
        skip_typechecking_elaborate = true;
        try
        {
          typecheck_type(ftype);
        }
        catch(...)
        {
          skip_typechecking_elaborate = old_skip;
          throw;
        }
        skip_typechecking_elaborate = old_skip;
        friends.push_back(ftype);
      }
    }
    for(auto &ftype : friends)
    {
      if(ftype.id() == ID_struct_tag || ftype.id() == ID_union_tag)
        symbol.type.add(ID_C_friends).get_sub().push_back(ftype);
    }
    return;
  }

  // we distinguish these whether there is a declarator
  if(declaration.declarators().empty())
  {
    typet &ftype = declaration.type();

    // must designate a class/union type.  N5008 [class.friend]/3: the type may
    // be given either as an elaborated-type-specifier (`friend class B;`, which
    // parses to ID_struct/ID_union) or as a simple-type-specifier naming an
    // already-declared class (`friend B;`, which parses to an ID_cpp_name that
    // typecheck_type below resolves to the class).
    if(
      ftype.id() != ID_struct && ftype.id() != ID_union &&
      ftype.id() != ID_cpp_name)
    {
      error().source_location = declaration.type().source_location();
      error() << "unexpected friend" << eom;
      throw 0;
    }

    if(ftype.find(ID_body).is_not_nil())
    {
      error().source_location = declaration.type().source_location();
      error() << "friend declaration must not have compound body" << eom;
      throw 0;
    }

    cpp_save_scopet saved_scope(cpp_scopes);
    // N5008 [dcl.type.elab]/3-4: an unqualified elaborated-type-specifier
    // (`friend class B;') is looked up -- and, if undeclared, declared --
    // in the innermost enclosing namespace, never in the class.  A
    // simple-type-specifier (`friend _Tidy_guard<vector>;', MSVC's
    // <vector>) names an existing type by ordinary lookup from the class
    // scope: the injected-class-name `vector' and the class's template
    // parameters are visible there ([temp.local]/1).
    if(ftype.id() != ID_cpp_name)
      cpp_scopes.go_to_global_scope();
    // N5008 [temp.inst]/2: a friend declaration does not require the class
    // to be complete, so a class template specialization it names is not
    // instantiated (libstdc++'s `friend _Sp_atomic<shared_ptr<_Tp>>;' in
    // __shared_ptr: _Sp_atomic's members name __shared_ptr's members, which
    // are not declared yet)
    const bool old_skip = skip_typechecking_elaborate;
    skip_typechecking_elaborate = true;
    try
    {
      typecheck_type(ftype);
    }
    catch(...)
    {
      skip_typechecking_elaborate = old_skip;
      throw;
    }
    skip_typechecking_elaborate = old_skip;
    symbol.type.add(ID_C_friends).move_to_sub(ftype);

    return;
  }

  // It should be a friend function.
  // Do the declarators.

#ifdef DEBUG
  std::cout << "friend declaration: " << declaration.pretty() << '\n';
#endif

  // N5008 [temp.friend]/1: a friend declaration whose declarator-id is a
  // template-id naming a specialization of a function template declared in
  // another scope (`friend constexpr partial_ordering
  // __cmp_cat::__make<partial_ordering>(__cmp_cat::_Ord) noexcept;' in
  // libstdc++ 16's <compare>) befriends that specialization and declares
  // nothing.  The declarator converter would create an unrelated weak
  // function symbol named after the template-id; the specialization that
  // instantiate_template later creates was then not a friend (its body,
  // calling the private constructor, was dropped).  Record the TEMPLATE
  // (the specialization-of-a-friend-template check below grants access to
  // its specializations).
  if(
    declaration.declarators().size() == 1 &&
    declaration.declarators().front().name().has_template_args())
  {
    const cpp_namet &friend_name = declaration.declarators().front().name();
    cpp_save_scopet saved_scope(cpp_scopes);
    cpp_typecheck_resolvet cpp_typecheck_resolve(*this);
    irep_idt fbase;
    cpp_template_args_non_tct fargs_unused;
    cpp_scopet *target_scope = nullptr;
    try
    {
      target_scope =
        &cpp_typecheck_resolve.resolve_scope(friend_name, fbase, fargs_unused);
    }
    catch(int)
    {
      target_scope = nullptr;
    }
    if(target_scope != nullptr)
    {
      const std::size_t friend_params = declaration.declarators()
                                          .front()
                                          .type()
                                          .find(ID_parameters)
                                          .get_sub()
                                          .size();
      std::vector<const symbolt *> matches;
      const cpp_scopet::lookup_kindt kind = friend_name.is_qualified()
                                              ? cpp_scopet::SCOPE_ONLY
                                              : cpp_scopet::RECURSIVE;
      for(const auto *id_ptr : target_scope->lookup(fbase, kind))
      {
        const symbolt *cand = symbol_table.lookup(id_ptr->identifier);
        if(
          cand == nullptr || !cand->type.get_bool(ID_is_template) ||
          cand->type.id() != ID_cpp_declaration)
        {
          continue;
        }
        const cpp_declarationt &cand_decl = to_cpp_declaration(cand->type);
        if(
          cand_decl.declarators().size() != 1 || cand_decl.declarators()
                                                     .front()
                                                     .type()
                                                     .find(ID_parameters)
                                                     .get_sub()
                                                     .size() != friend_params)
        {
          continue;
        }
        matches.push_back(cand);
      }
      for(const symbolt *befriended : matches)
      {
        irept friend_entry;
        friend_entry.set(ID_identifier, befriended->name);
        symbol.type.add(ID_C_friends).move_to_sub(friend_entry);
      }
      if(!matches.empty())
        return;
    }
  }

  for(auto &sub_it : declaration.declarators())
  {
#ifdef DEBUG
    std::cout << "decl: " << sub_it.pretty() << "\n with value "
              << sub_it.value().pretty() << '\n';
    std::cout << "  scope: " << cpp_scopes.current_scope().prefix << '\n';
#endif

    bool defaulted_friend = false;
    if(sub_it.value().is_not_nil())
    {
      // Handle = default on friend functions (e.g., friend operator==)
      if(
        sub_it.value().id() == ID_code &&
        to_code(sub_it.value()).get_statement() == ID_default)
      {
        defaulted_friend = true;
        sub_it.value() = codet(ID_block);
        sub_it.value().add_source_location() = declaration.source_location();
      }
      declaration.member_spec().set_inline(true);
    }

    cpp_declarator_convertert cpp_declarator_converter(*this);
    cpp_declarator_converter.is_friend = true;
    // N5008 [temp.inst]/5: the definition of a friend function defined in a
    // class template specialization (a "hidden friend") is instantiated only
    // if it is odr-used -- libstdc++'s _Rb_tree `operator<' compares the
    // elements, which may have no operator< at all
    struct friend_flag_guardt
    {
      bool &flag;
      const bool saved;
      friend_flag_guardt(bool &_flag, bool value) : flag(_flag), saved(_flag)
      {
        flag = value;
      }
      ~friend_flag_guardt()
      {
        flag = saved;
      }
    };
    // ... also in a member class of such a specialization ([temp.pre]/8.3:
    // its members are templated entities, too) -- libc++'s
    // iota_view<int, unreachable_sentinel_t>::__sentinel's `operator-'
    bool in_template_instance =
      symbol.type.find(ID_C_template_arguments).is_not_nil();
    {
      const auto scope_it = cpp_scopes.id_map.find(symbol.name);
      const cpp_idt *scope =
        scope_it == cpp_scopes.id_map.end() ? nullptr : scope_it->second;
      while(scope != nullptr && !in_template_instance && scope->has_parent() &&
            scope->get_parent().is_class())
      {
        scope = &scope->get_parent();
        const symbolt *enclosing = symbol_table.lookup(scope->identifier);
        in_template_instance =
          enclosing != nullptr &&
          enclosing->type.find(ID_C_template_arguments).is_not_nil();
      }
    }
    friend_flag_guardt friend_flag_guard{
      defining_friend_of_template_instance,
      sub_it.value().is_not_nil() && in_template_instance};
    const symbolt &conv_symb = cpp_declarator_converter.convert(
      declaration.type(),
      declaration.storage_spec(),
      declaration.member_spec(),
      sub_it);
    // N5008 [basic.lookup.argdep]/4.2: argument-dependent lookup finds the
    // friend from the point of its declaration in the class, also when the
    // function is redeclared at namespace scope later
    note_source_order(
      conv_symb.name, declaration, sub_it.value().id() == ID_code);
    // [dcl.fct.def.default]/5: explicitly defaulted on its first declaration,
    // recorded as for members (#explicitly_defaulted)
    if(defaulted_friend)
    {
      symbol_table.get_writeable_ref(conv_symb.name)
        .type.set("#explicitly_defaulted", true);
    }
    exprt symb_expr = cpp_symbol_expr(conv_symb);
    symbol.type.add(ID_C_friends).move_to_sub(symb_expr);
  }
}

/// Register the member declared by \p declarator lazily: the type could not
/// be resolved now (a typedef aliasing a class template specialization that
/// cannot be instantiated yet, or a data member of such a type).  The member
/// gets the unresolved type marked `ID_C_lazy_member_type` and, for a
/// typedef, a typedef symbol in the class scope, so that sibling members that
/// name it still resolve; a use that needs the resolved type retries at the
/// use site (ensure_member_complete).
/// \return false when the declarator has no usable name
bool cpp_typecheckt::register_lazy_member(
  const cpp_declarationt &declaration,
  const cpp_declaratort &declarator,
  struct_typet::componentst &components,
  const irep_idt &access,
  bool is_static,
  bool is_typedef,
  bool is_mutable)
{
  const auto &name_sub = declarator.name().get_sub();
  if(name_sub.empty())
    return false;
  const irep_idt base_name = name_sub.front().get(ID_identifier);
  if(base_name.empty())
    return false;

  // Capture the class-scope identifier for later
  // re-resolution by `ensure_member_complete`: the helper
  // needs to switch into this scope to give member-typedef
  // resolution a chance.  Also capture the unresolved
  // cpp_name so the source survives the `declaration.type()`
  // being mutated by other declarators in the same
  // declaration list.
  const irep_idt class_scope_id = cpp_scopes.current_scope().identifier;
  typet lazy_source = declaration.type();

  if(is_typedef)
  {
    // Lazy typedef registration.  Build the symbol the
    // way `cpp_declarator_convertert` would, but with the
    // unresolved cpp_name preserved as the aliased type
    // and the lazy marker so callers know to retry
    // resolution at the use site (see
    // `cpp_typecheckt::ensure_member_complete`).
    const irep_idt sym_name =
      id2string(cpp_scopes.current_scope().prefix) + id2string(base_name);
    if(!symbol_table.has_symbol(sym_name))
    {
      symbolt typedef_sym;
      typedef_sym.name = sym_name;
      typedef_sym.base_name = base_name;
      typedef_sym.pretty_name = base_name;
      typedef_sym.type = lazy_source;
      typedef_sym.type.set(ID_C_lazy_member_type, true);
      typedef_sym.type.set(ID_lazy_type_source, class_scope_id);
      typedef_sym.location = declarator.source_location();
      typedef_sym.mode = ID_cpp;
      typedef_sym.module = module;
      typedef_sym.is_type = true;
      typedef_sym.is_macro = true;
      if(symbol_table.insert(std::move(typedef_sym)).second)
      {
        cpp_idt &id =
          cpp_scopes.put_into_scope(symbol_table.lookup_ref(sym_name));
        id.id_class = cpp_idt::id_classt::TYPEDEF;
      }
    }

    struct_typet::componentt comp(base_name, lazy_source);
    comp.set_base_name(base_name);
    comp.set(ID_access, access);
    comp.set(ID_is_type, true);
    comp.set(ID_C_lazy_member_type, true);
    comp.set(ID_lazy_type_source, class_scope_id);
    comp.add_source_location() = declarator.source_location();
    components.push_back(std::move(comp));
  }
  else
  {
    struct_typet::componentt comp(base_name, lazy_source);
    comp.set_base_name(base_name);
    comp.set(ID_access, access);
    if(is_static)
      comp.set(ID_is_static, true);
    if(is_mutable)
      comp.set(ID_is_mutable, true);
    comp.set(ID_C_lazy_member_type, true);
    comp.set(ID_lazy_type_source, class_scope_id);
    comp.add_source_location() = declarator.source_location();
    components.push_back(std::move(comp));
  }
  return true;
}

/// N5008 [class.member.lookup]/3: outside a complete-class context, a name
/// is searched for from its point of use.  Constructors are type-checked
/// after all other members of the class (typecheck_compound_body), so an
/// unqualified class name in a constructor parameter type would also find a
/// member declared after the constructor -- libc++'s
/// chrono::year_month_day_last has `year_month_day_last(const
/// month_day_last &)` and later a member function `month_day_last()`.  (If
/// the two searches differ, the program is ill-formed, no diagnostic
/// required, [class.member.lookup]/6; Clang and GCC accept it.)  Replace
/// such a parameter type, at the constructor's position, by the class it
/// names there: a class found before any member of that name is declared.
void cpp_typecheckt::pin_constructor_parameter_class_names(
  cpp_declaratort &declarator)
{
  for(auto &p : declarator.type().add(ID_parameters).get_sub())
  {
    if(p.id() != ID_cpp_declaration)
      continue;
    typet &ptype = static_cast<cpp_declarationt &>(p).type();
    // the base type of the parameter (cv-qualifiers in a merged_type)
    typet *name_type = &ptype;
    if(ptype.id() == ID_merged_type)
    {
      for(auto &sub : to_type_with_subtypes(ptype).subtypes())
        if(sub.id() == ID_cpp_name)
          name_type = &sub;
    }
    if(
      name_type->id() != ID_cpp_name || name_type->get_sub().size() != 1 ||
      name_type->get_sub().front().id() != ID_name)
    {
      continue;
    }
    const irep_idt &name = name_type->get_sub().front().get(ID_identifier);
    // a member of that name declared so far: the ordinary lookup is right
    if(!cpp_scopes.current_scope().lookup(name, cpp_scopet::SCOPE_ONLY).empty())
      continue;
    const auto ids = cpp_scopes.current_scope().get_parent().lookup(
      name, cpp_scopet::RECURSIVE, cpp_idt::id_classt::CLASS);
    if(ids.size() != 1)
      continue;
    const symbolt *class_symbol =
      symbol_table.lookup((*ids.begin())->identifier);
    if(
      class_symbol == nullptr || !class_symbol->is_type ||
      (class_symbol->type.id() != ID_struct &&
       class_symbol->type.id() != ID_union))
    {
      continue;
    }
    // the class as a struct/union tag, keeping the cpp_name's qualifiers
    typet tag = class_symbol->type.id() == ID_union
                  ? static_cast<typet>(union_tag_typet{class_symbol->name})
                  : static_cast<typet>(struct_tag_typet{class_symbol->name});
    tag.add_source_location() = name_type->source_location();
    *name_type = tag;
  }
}

/// N5008 [class.inhctor.init]/1: initializing an object of class D by a
/// constructor inherited from base B initializes the B subobject by that
/// constructor (the arguments forwarded, /1 second sentence) and every other
/// base and member as by a defaulted default constructor of D -- including
/// D's default member initializers and its virtual table pointers.  Build
/// the declaration of that constructor of D, `D(P1 a1, ..., Pn an) :
/// B(static_cast<P1 &&>(a1), ...) {}` (an lvalue reference parameter is
/// passed as is); full_member_initialization adds the rest.
/// \param symbol: the class D
/// \param base: D's base B
/// \param base_symbol: the symbol of B
/// \param constructor_type: the type of the inherited constructor of B
/// \return the constructor declaration
cpp_declarationt cpp_typecheckt::inherited_constructor_declaration(
  const symbolt &symbol,
  const exprt &base,
  const symbolt &base_symbol,
  const code_typet &constructor_type) const
{
  const source_locationt &source_location = symbol.type.source_location();
  cpp_declarationt ctor;
  default_ctor(source_location, symbol.base_name, ctor);
  ctor.set("#inherited_constructor", true);
  cpp_declaratort &decl = ctor.declarators().front();
  decl.type().remove("#is_implicit_ctor");
  irept &parameters = decl.type().add(ID_parameters);

  codet base_init{ID_member_initializer};
  base_init.add_source_location() = source_location;
  base_init.set(ID_member, cpp_namet{base_symbol.base_name, source_location});
  base_init.add("#base_type") = base.type();

  const auto &base_parameters = constructor_type.parameters();
  for(std::size_t i = 1; i < base_parameters.size(); ++i)
  {
    const typet &parameter_type = base_parameters[i].type();
    const irep_idt name = "__inherited_argument" + std::to_string(i);

    cpp_declaratort parameter_declarator;
    parameter_declarator.set(ID_name, cpp_namet{name, source_location});
    parameter_declarator.type().make_nil();
    parameter_declarator.add_source_location() = source_location;
    if(base_parameters[i].has_default_value())
    {
      // the base's default argument (perhaps still deferred, checked in
      // B's scope at a call)
      exprt default_value = base_parameters[i].default_value();
      if(default_value.id() != ID_cpp_deferred_default_argument)
        already_typechecked_exprt::make_already_typechecked(default_value);
      parameter_declarator.value() = std::move(default_value);
    }
    else
      parameter_declarator.add(ID_value).make_nil();

    cpp_declarationt parameter_declaration;
    parameter_declaration.type() = parameter_type;
    parameter_declaration.add_to_operands(std::move(parameter_declarator));
    parameter_declaration.add_source_location() = source_location;
    parameters.get_sub().push_back(std::move(parameter_declaration));

    if(is_reference(parameter_type))
    {
      base_init.add_to_operands(cpp_namet{name, source_location}.as_expr());
      continue;
    }
    // an object or rvalue reference parameter is forwarded as an xvalue
    const typet &referee = is_rvalue_reference(parameter_type)
                             ? to_pointer_type(parameter_type).base_type()
                             : parameter_type;
    exprt forward{"explicit-typecast", pointer_type(referee)};
    forward.type().set(ID_C_reference, true);
    forward.type().set(ID_C_rvalue_reference, true);
    forward.get_sub().push_back(cpp_namet{name, source_location});
    forward.add_source_location() = source_location;
    base_init.add_to_operands(std::move(forward));
  }

  irept &initializers = decl.add(ID_member_initializers);
  initializers.id(ID_member_initializers);
  initializers.move_to_sub(base_init);
  return ctor;
}

/// N5008 [namespace.udecl]/11: a constructor inherited by a
/// using-declaration is hidden by a constructor of the class with the same
/// parameter-type-list.
/// \param declarator: the inherited constructor's declarator
/// \param class_tag: the class's identifier
/// \param components: the class's components converted so far, including
///   its own constructors
/// \return whether a constructor among \p components hides it
bool cpp_typecheckt::inherited_constructor_is_hidden(
  const cpp_declaratort &declarator,
  const irep_idt &class_tag,
  const struct_typet::componentst &components)
{
  std::vector<typet> parameter_types;
  for(const auto &parameter : declarator.type().find(ID_parameters).get_sub())
  {
    parameter_types.push_back(
      static_cast<const cpp_declarationt &>(parameter).type());
  }
  for(const auto &component : components)
  {
    if(
      component.type().id() != ID_code ||
      to_code_type(component.type()).return_type().id() != ID_constructor)
    {
      continue;
    }
    // the class's own constructors, not the base's (copied as members)
    const auto &parameters = to_code_type(component.type()).parameters();
    if(
      parameters.size() != parameter_types.size() + 1 ||
      parameters.front().type().id() != ID_pointer ||
      to_pointer_type(parameters.front().type()).base_type() !=
        struct_tag_typet{class_tag})
    {
      continue;
    }
    bool same = true;
    for(std::size_t i = 0; same && i < parameter_types.size(); ++i)
      same = parameters[i + 1].type() == parameter_types[i];
    if(same)
      return true;
  }
  return false;
}

/// N5008 [class.default.ctor]/2.3: whether a default constructor of class
/// type \p type would find no usable candidate.  A class whose
/// constructors were all removed (none is left, but it declares some) has
/// none; one with a constructor template, or with no constructor at all
/// (implicitly declared, or an aggregate), is assumed to have one.
static bool class_lacks_default_constructor(const struct_typet &type)
{
  if(type.get_bool("has_template_constructor"))
    return false;
  bool any_ctor = false;
  for(const auto &c : type.components())
  {
    if(c.get_bool(ID_from_base) || c.type().id() != ID_code)
      continue;
    const code_typet &ct = to_code_type(c.type());
    if(ct.return_type().id() != ID_constructor)
      continue;
    any_ctor = true;
    if(c.get(ID_access) == ID_noaccess)
      continue;
    bool all_defaulted = true;
    for(std::size_t i = 1; i < ct.parameters().size(); ++i)
    {
      const auto &p = ct.parameters()[i];
      if(p.default_value().is_nil() && p.get_base_name() != "@most_derived")
        all_defaulted = false;
    }
    if(all_defaulted)
      return false;
  }
  return any_ctor;
}

bool cpp_typecheckt::has_subobject_without_default_constructor(
  const struct_typet &type)
{
  for(const auto &b : type.bases())
  {
    if(b.type().id() != ID_struct_tag)
      continue;
    const symbolt &base_sym = lookup(to_struct_tag_type(b.type()));
    if(
      base_sym.type.id() == ID_struct &&
      class_lacks_default_constructor(to_struct_type(base_sym.type)))
    {
      return true;
    }
  }
  for(const auto &c : type.components())
  {
    if(
      c.get_bool(ID_from_base) || c.get_bool(ID_is_type) ||
      c.get_bool(ID_is_static) || c.type().id() != ID_struct_tag ||
      c.find(ID_C_default_value).is_not_nil() || c.get_bool(ID_C_is_padding))
    {
      continue;
    }
    const symbolt &m_sym = lookup(to_struct_tag_type(c.type()));
    if(
      m_sym.type.id() == ID_struct &&
      class_lacks_default_constructor(to_struct_type(m_sym.type)))
    {
      return true;
    }
  }
  return false;
}

/// Whether the destructor of the class \p type (an array: of its element
/// class) has a potentially-throwing exception specification (N5008
/// [except.spec]/1); a class without a declared destructor has a trivial,
/// non-throwing one.
bool destructor_is_potentially_throwing(const typet &type, const namespacet &ns)
{
  const typet *t = &type;
  while(t->id() == ID_array)
    t = &to_array_type(*t).element_type();
  if(t->id() != ID_struct_tag && t->id() != ID_union_tag)
    return false;
  const symbolt *class_symbol =
    ns.get_symbol_table().lookup(to_tag_type(*t).get_identifier());
  if(
    class_symbol == nullptr || (class_symbol->type.id() != ID_struct &&
                                class_symbol->type.id() != ID_union))
  {
    return false;
  }
  for(const auto &c : to_struct_union_type(class_symbol->type).components())
  {
    if(
      c.type().id() == ID_code && !c.get_bool(ID_from_base) &&
      to_code_type(c.type()).return_type().id() == ID_destructor)
    {
      return !c.type().get_bool("#C_noexcept");
    }
  }
  return false;
}

/// N5008 [except.spec]/7: a destructor without a noexcept-specifier (or an
/// implicitly-declared one) is potentially-throwing if and only if the
/// destructor of a potentially constructed subobject ([special]/7: the
/// non-static data members, the non-virtual direct bases and, unless the
/// class is abstract, the virtual bases) is, or it is virtual and the
/// destructor of a virtual base is.  [except.spec]/9: a deallocation
/// function without one is non-throwing.  Mark the non-throwing ones
/// (\#C_noexcept, as an explicit noexcept does).
void cpp_typecheckt::implicit_exception_specifications(symbolt &symbol)
{
  if(symbol.type.id() != ID_struct && symbol.type.id() != ID_union)
    return;
  struct_union_typet &class_type = to_struct_union_type(symbol.type);
  const namespacet ns{symbol_table};

  bool is_abstract = false;
  for(const auto &c : class_type.components())
    is_abstract = is_abstract || c.get_bool(ID_is_pure_virtual);
  std::list<irep_idt> virtual_bases;
  if(symbol.type.id() == ID_struct)
    get_virtual_bases(to_struct_type(symbol.type), virtual_bases);

  // [except.spec]/2 with [class.mem.general]/9.4: the noexcept-specifier
  // of a member function is a complete-class context; evaluate the kept
  // expressions now that the members are declared
  {
    cpp_save_scopet saved_scope{cpp_scopes};
    cpp_scopes.set_scope(symbol.name);
    for(auto &c : class_type.components())
    {
      if(c.type().id() != ID_code)
        continue;
      symbolt *function = symbol_table.get_writeable(c.get_name());
      const bool on_component =
        c.type().find("#C_noexcept_expression").is_not_nil();
      const bool on_symbol =
        function != nullptr && function->type.id() == ID_code &&
        function->type.find("#C_noexcept_expression").is_not_nil();
      if(!on_component && !on_symbol)
        continue;
      typet &evaluated = on_component ? c.type() : function->type;
      // [except.spec]/12: the noexcept-specifier of a member of a class
      // template specialization is instantiated only when needed;
      // evaluating it here instantiated templates the program does not use
      // (view_interface<take_view<int *>> for `arr | views::take(3)', whose
      // presence then misled overload resolution).  Keep it, with the
      // template arguments, for needed_exception_specification.
      if(symbol.type.get_bool(ID_template_class_instance))
      {
        if(on_symbol && !on_component)
          c.type().add("#C_noexcept_expression") =
            function->type.find("#C_noexcept_expression");
        if(
          on_component && function != nullptr && function->type.id() == ID_code)
          function->type.add("#C_noexcept_expression") =
            c.type().find("#C_noexcept_expression");
        deferred_exception_specifications.emplace(
          c.get_name(),
          deferred_exception_specificationt{symbol.name, template_map});
        continue;
      }
      // [expr.prim.this]/4: `this' may appear in the declarator of an
      // implicit object member function (`noexcept(noexcept(b()))' calls
      // `this->b()')
      exprt &this_expr = cpp_scopes.current_scope().this_expr;
      const exprt saved_this = this_expr;
      const auto &parameters = to_code_type(evaluated).parameters();
      if(!parameters.empty() && parameters.front().get_this())
      {
        this_expr = symbol_exprt{
          parameters.front().get_identifier(), parameters.front().type()};
      }
      evaluate_noexcept_expression(evaluated);
      this_expr = saved_this;
      for(typet *t :
          {&c.type(), function != nullptr ? &function->type : nullptr})
      {
        if(t == nullptr || t->id() != ID_code)
          continue;
        t->remove("#C_noexcept_expression");
        t->set("#C_noexcept", evaluated.get_bool("#C_noexcept"));
        t->set(
          "#C_noexcept_unevaluated",
          evaluated.get_bool("#C_noexcept_unevaluated"));
      }
    }
  }

  for(auto &c : class_type.components())
  {
    if(
      c.type().id() != ID_code || c.get_bool(ID_from_base) ||
      c.type().get_bool("#C_explicit_exception_specification") ||
      c.type().get_bool("#C_noexcept"))
    {
      continue;
    }
    const irep_idt &base_name = c.get_base_name();
    const bool is_destructor =
      to_code_type(c.type()).return_type().id() == ID_destructor;
    // the front end names them after the operators' ids
    // (ID_cpp_delete, ID_cpp_delete_array)
    const bool is_deallocation =
      base_name == "operator" + id2string(ID_cpp_delete) ||
      base_name == "operator" + id2string(ID_cpp_delete_array);
    if(!is_destructor && !is_deallocation)
      continue;

    bool potentially_throwing = false;
    if(is_destructor)
    {
      for(const auto &m : class_type.components())
      {
        if(
          m.type().id() != ID_code && !m.get_bool(ID_is_static) &&
          !m.get_bool(ID_is_type) && !m.get_bool(ID_from_base) &&
          !m.get_is_padding() &&
          destructor_is_potentially_throwing(m.type(), ns))
        {
          potentially_throwing = true;
        }
      }
      if(symbol.type.id() == ID_struct)
      {
        for(const auto &b : to_struct_type(symbol.type).bases())
        {
          if(
            !b.get_bool(ID_virtual) &&
            destructor_is_potentially_throwing(
              static_cast<const typet &>(b.find(ID_type)), ns))
          {
            potentially_throwing = true;
          }
        }
      }
      const bool is_virtual = c.get_bool(ID_is_virtual);
      if(!is_abstract || is_virtual)
      {
        for(const auto &vb : virtual_bases)
        {
          if(destructor_is_potentially_throwing(struct_tag_typet{vb}, ns))
            potentially_throwing = true;
        }
      }
    }
    if(potentially_throwing)
      continue;

    c.type().set("#C_noexcept", true);
    if(symbolt *function = symbol_table.get_writeable(c.get_name()))
    {
      if(function->type.id() == ID_code)
        function->type.set("#C_noexcept", true);
    }
  }
}

void cpp_typecheckt::needed_exception_specification(const irep_idt &function)
{
  const auto entry = deferred_exception_specifications.find(function);
  if(entry == deferred_exception_specifications.end())
    return;
  const deferred_exception_specificationt deferred = entry->second;
  deferred_exception_specifications.erase(entry);
  symbolt *function_symbol = symbol_table.get_writeable(function);
  symbolt *class_symbol = symbol_table.get_writeable(deferred.class_name);
  if(
    function_symbol == nullptr || function_symbol->type.id() != ID_code ||
    class_symbol == nullptr ||
    (class_symbol->type.id() != ID_struct &&
     class_symbol->type.id() != ID_union))
  {
    return;
  }

  // in the class's scope, with its template arguments and with `this'
  // ([class.mem.general]/9.4, [expr.prim.this]/4)
  cpp_saved_template_mapt saved_map{template_map};
  template_map = deferred.template_map;
  cpp_save_scopet saved_scope{cpp_scopes};
  cpp_scopes.set_scope(deferred.class_name);
  exprt &this_expr = cpp_scopes.current_scope().this_expr;
  const exprt saved_this = this_expr;
  const auto &parameters = to_code_type(function_symbol->type).parameters();
  if(!parameters.empty() && parameters.front().get_this())
  {
    this_expr = symbol_exprt{
      parameters.front().get_identifier(), parameters.front().type()};
  }
  typet evaluated = function_symbol->type;
  evaluate_noexcept_expression(evaluated, false);
  this_expr = saved_this;

  auto apply = [&](typet &type)
  {
    type.remove("#C_noexcept_expression");
    type.set("#C_noexcept", evaluated.get_bool("#C_noexcept"));
    type.set(
      "#C_noexcept_unevaluated", evaluated.get_bool("#C_noexcept_unevaluated"));
  };
  apply(function_symbol->type);
  for(auto &c : to_struct_union_type(class_symbol->type).components())
    if(c.get_name() == function && c.type().id() == ID_code)
      apply(c.type());
}

void cpp_typecheckt::typecheck_compound_body(symbolt &symbol)
{
  // A typedef/alias declaration defers the elaboration of the class template
  // specialization it NAMES (skip_typechecking_elaborate, N5008 [temp.inst]/2).
  // That deferral is about the alias's own type only: once a class body IS
  // being type-checked -- here, possibly because a qualified name looked into
  // it ([temp.inst]/2) from within that alias -- its bases and members are
  // real uses, and the specializations they require must be elaborated.
  // Otherwise `using invoke_result_t = __invoke_of<F, A...>::type' left
  // __invoke_of's base `enable_if<...>' unelaborated and `type' unresolved.
  struct skip_elaborate_guardt final
  {
    explicit skip_elaborate_guardt(bool &_flag) : flag(_flag), saved(_flag)
    {
      flag = false;
    }
    ~skip_elaborate_guardt()
    {
      flag = saved;
    }
    bool &flag;
    const bool saved;
  } skip_elaborate_guard{skip_typechecking_elaborate};

  // exception-safe: convert_function reads the depth to tell a body
  // conversion that failed while some class is incomplete from one that
  // failed on its own ([temp.inst]/4 re-queueing)
  struct depth_guardt
  {
    unsigned &depth;
    explicit depth_guardt(unsigned &d) : depth(d)
    {
      ++depth;
    }
    ~depth_guardt()
    {
      --depth;
    }
  } depth_guard{compound_body_depth};

  // the class is being defined: incomplete ([class.mem.general]/8)
  struct being_defined_guardt
  {
    std::set<irep_idt> &classes;
    const irep_idt name;
    const bool inserted;
    being_defined_guardt(std::set<irep_idt> &_classes, const irep_idt &_name)
      : classes(_classes), name(_name), inserted(_classes.insert(_name).second)
    {
    }
    ~being_defined_guardt()
    {
      if(inserted)
        classes.erase(name);
    }
  } being_defined_guard{classes_being_defined, symbol.name};

  cpp_save_scopet saved_scope(cpp_scopes);

  // enter scope of compound
  cpp_scopes.set_scope(symbol.name);

  PRECONDITION(symbol.type.id() == ID_struct || symbol.type.id() == ID_union);

  struct_union_typet &type = to_struct_union_type(symbol.type);

  // Per N5008 [class.pre]/2: "the class-name is also inserted into
  // the scope of the class itself; this is known as the
  // injected-class-name" — the class name is in scope from the
  // declarative-region of its definition.  Set `ID_name` (and
  // collapse the parser's cpp_name `ID_tag` into the resolved
  // symbol name) BEFORE doing any base or member elaboration.  If
  // base resolution then throws (e.g. a base-class template
  // instantiation can't complete), downstream consumers can at
  // least recognise the struct by its `ID_name` rather than
  // crashing on an empty identifier in
  // `cpp_scopes.set_scope("")`.  This is the architectural
  // ordering fix for Category A in the 2026-05-17 review.
  symbol.type.set(ID_name, symbol.name);
  if(symbol.type.find(ID_tag).id() == ID_cpp_name)
    symbol.type.set(ID_tag, symbol.base_name);

  // pull the base types in
  if(!type.find(ID_bases).get_sub().empty())
  {
    if(type.id() == ID_union)
    {
      error().source_location = symbol.location;
      error() << "union types must not have bases" << eom;
      throw 0;
    }

    // Per N5008 [class.derived.general]/2: failure to
    // elaborate one base class (e.g. a class template
    // specialization whose body cannot complete because of an
    // upstream depth/structural limit, or a dependent base name
    // that resolves to an incomplete struct) must not abandon
    // the entire derived class.  The derived class still has its
    // own declarative region per [basic.scope.class] and its
    // body members are independently observable.  Mark the type
    // with `#unresolved_base` so downstream consumers
    // (constructor synthesis, vtable walk, member-name lookup
    // via inheritance) can skip the inherited-member work
    // gracefully and continue body elaboration here.
    //
    // ONLY APPLY DURING TEMPLATE INSTANTIATION
    // (`!instantiation_stack.empty()`): a base of a user-code
    // class that fails to elaborate is a CONVERSION ERROR, not
    // silently recovered.  Recovery is only meaningful for
    // libstdc++ / CBMC-internal template specializations
    // whose elaboration fails due to CBMC's depth/structural
    // limits, not the user's intent.
    //
    // This is the architectural fix for Category A-deep
    // (`cpp-frontend-review-2026-05-17.md`): irept and 61 other
    // src/util/ classes inherit from a class template whose
    // instantiation fails on libstdc++; pre-recovery the throw
    // escaped `typecheck_compound_body`, leaving the class with
    // ID_name set but zero registered components.  Consequence:
    // 62 dog-food failures with "symbol X is unknown" on member
    // access.  Recovery here keeps the body loop running so
    // members register normally.
    const bool allow_recovery = !instantiation_stack.empty();
    const std::size_t errors_before =
      get_message_handler().get_message_count(messaget::M_ERROR);
    // Save state of the current class scope's `secondary_scopes`
    // vector so we can roll back any partial additions made by
    // `typecheck_compound_bases` before the throw.  Without this
    // rollback, dangling secondary-scope pointers persist on the
    // class scope and method bodies typechecked later may walk
    // into freed/uninitialised cpp_idt nodes.
    const std::size_t saved_secondary_count =
      cpp_scopes.current_scope().secondary_scopes_size();
    const std::size_t saved_using_count =
      cpp_scopes.current_scope().using_scopes_size();
    try
    {
      typecheck_compound_bases(to_struct_type(type));
    }
    catch(...)
    {
      if(!allow_recovery || class_derived_from_itself)
        throw;
      get_message_handler().set_message_count(messaget::M_ERROR, errors_before);
      // Roll back partial scope linkage.
      cpp_scopes.current_scope().truncate_secondary_scopes(
        saved_secondary_count);
      cpp_scopes.current_scope().truncate_using_scopes(saved_using_count);

      symbol.type.set(ID_C_unresolved_base, true);
      // The throw escaped mid-processing of the bases array;
      // entries beyond the failure point may be unresolved
      // cpp_names rather than the post-resolution `ID_base`
      // exprs that downstream consumers (constructor synthesis,
      // vtable walk, member-name lookup via inheritance)
      // require.  Clear the array entirely — the class is
      // recovered as if it had no base classes.
      symbol.type.add(ID_bases).get_sub().clear();
    }
  }

  exprt &body = static_cast<exprt &>(type.add(ID_body));
  struct_union_typet::componentst &components = type.components();

  // N5008 [class.compare.default]/4: if the member-specification declares
  // no member or friend named operator==, an == operator function is
  // declared for each defaulted three-way comparison operator function,
  // with the same access, parameters and class scope, the return type bool
  // and the declarator-id operator==; it is defined as defaulted.
  {
    const auto operator_symbol = [](const cpp_declaratort &d) -> irep_idt
    {
      const auto &parts = d.name().get_sub();
      if(parts.size() == 2 && parts[0].id() == ID_operator)
        return parts[1].id();
      return irep_idt{};
    };
    bool declares_equality = false;
    std::vector<std::size_t> defaulted_spaceship;
    for(std::size_t i = 0; i < body.operands().size(); ++i)
    {
      const exprt &item = body.operands()[i];
      if(item.id() != ID_cpp_declaration)
        continue;
      const cpp_declarationt &declaration = to_cpp_declaration(item);
      for(const auto &d : declaration.declarators())
      {
        const irep_idt op = operator_symbol(d);
        if(op == "==")
          declares_equality = true;
        else if(
          op == "<=>" && d.value().id() == ID_code &&
          to_code(d.value()).get_statement() == ID_default)
        {
          defaulted_spaceship.push_back(i);
        }
      }
    }
    if(!declares_equality)
    {
      for(const std::size_t i : defaulted_spaceship)
      {
        cpp_declarationt equality = to_cpp_declaration(body.operands()[i]);
        equality.type() = c_bool_type();
        for(auto &d : equality.declarators())
        {
          d.name().get_sub()[1] = irept{"=="};
          // the return type is replaced with bool ([class.compare.default]
          // /4): a declarator's own trailing return type goes too
          d.type().remove(ID_C_trailing_return_type);
        }
        equality.set("#implicit_defaulted_equality", true);
        body.operands().push_back(std::move(equality));
      }
    }
  }

  // (`set(ID_name, symbol.name)` already done above before bases.)

  // default access
  irep_idt access = type.default_access();

  bool found_ctor = false;
  bool found_dtor = false;
  // the class declares its own default constructor (zero / all-defaulted
  // parameters)
  bool found_own_default_ctor = false;
  // a using-declaration inherits the base's default constructor
  // ([class.inhctor.init])
  bool inherited_default_ctor = false;
  // N5008 [class.inhctor.init]/1: the constructors a using-declaration
  // inherits, as constructors of this class (inherited_constructor_declaration)
  std::vector<std::pair<irep_idt, cpp_declarationt>> inherited_ctors;

  // we first do everything _but_ the constructors

  // N5008 [dcl.type.elab], [basic.scope.pdecl]: an elaborated-type-
  // specifier `class X` in a member declaration's parameter list
  // FIRST-declares X in the nearest enclosing namespace scope, and later
  // members may then use the plain name X (the shape of
  // `explicit resolvert(class cpp_typecheckt &); ... cpp_typecheckt &m;`).
  // Constructors are deferred to the second pass below, so their
  // parameters' elaborated declarations would register only AFTER the
  // data members that use the name; pre-register them here.  Only
  // bodyless struct/union types with a tag are elaborated specifiers,
  // and typecheck_compound_type is idempotent for already-known tags
  // (tag_scope reuses the existing class).
  Forall_operands(it, body)
  {
    if(it->id() != ID_cpp_declaration)
      continue;
    cpp_declarationt &declaration = to_cpp_declaration(*it);
    if(!declaration.is_constructor() || declaration.is_template())
      continue;
    for(auto &declarator : declaration.declarators())
    {
      typet &dtype = declarator.type();
      if(dtype.id() != ID_function_type)
        continue;
      for(auto &parameter : dtype.add(ID_parameters).get_sub())
      {
        if(parameter.id() != ID_cpp_declaration)
          continue;
        auto &param_decl =
          static_cast<cpp_declarationt &>(static_cast<irept &>(parameter));
        typet &ptype = param_decl.type();
        if(
          (ptype.id() == ID_struct || ptype.id() == ID_union) &&
          ptype.find(ID_tag).is_not_nil() && ptype.find(ID_body).is_nil() &&
          !ptype.get_bool(ID_C_tag_only_declaration))
        {
          typet tmp = ptype;
          try
          {
            typecheck_compound_type(to_struct_union_type(tmp));
          }
          catch(...)
          {
            // best-effort pre-registration only; the real parameter
            // conversion in the second pass diagnoses genuine errors
          }
        }
      }
    }
  }

  Forall_operands(it, body)
  { // a member declaration that cannot be formed is an error of the
    // class, also in an instantiation (see the handler below); one that
    // needs a class that is not complete yet is handled by the
    // incomplete_dependency_exceptiont handlers
    const std::size_t member_errors_before =
      get_message_handler().get_message_count(messaget::M_ERROR);
    try
    {
      if(it->id() == ID_cpp_declaration)
      {
        cpp_declarationt &declaration = to_cpp_declaration(*it);

        if(declaration.member_spec().is_friend())
        {
          typecheck_friend_declaration(symbol, declaration);
          continue; // done
        }

        make_abbreviated_function_template(declaration);

        if(declaration.is_template())
        {
          if(declaration.is_constructor())
          {
            found_ctor = true;
            // Mark the struct as having a constructor so cpp_is_pod
            // returns false even though the constructor is a template
            // and not stored as a regular component.
            symbol.type.set("has_template_constructor", true);
          }
          else if(declaration.type().id() == "cpp-cast-operator")
          {
            // Phase 4B target-type-threading: mark classes with
            // template conversion operators so
            // `user_defined_conversion_sequence` can find them when
            // looking for [temp.deduct.conv]/1 candidates.  Mirrors
            // `has_template_constructor` above.
            symbol.type.set("has_template_conversion_operator", true);
          }
          // remember access mode
          declaration.set(ID_C_access, access);
          convert_template_declaration(declaration);
          continue;
        }

        if(declaration.type().id().empty())
          continue;

        bool is_typedef = declaration.is_typedef();

        // N5008 [temp.inst]/2, [basic.def.odr]: a declaration whose every
        // declarator forms a pointer or reference to the decl-specifier's
        // type (`typedef _Rb_tree_node<_Val> *_Link_type;',
        // `_Base_ptr _M_parent;') does not require that type to be complete,
        // so a class template specialization it names is not instantiated
        // here; it is where completeness is required.  libstdc++'s
        // `std::set<X>' named while X is still incomplete otherwise
        // instantiated the node type -- with its
        // `unsigned char _M_storage[sizeof(X)]' -- too early.
        struct skip_elaborate_for_indirectiont
        {
          skip_elaborate_for_indirectiont(bool &flag, bool indirection)
            : flag(flag), saved(flag)
          {
            if(indirection)
              flag = true;
          }
          ~skip_elaborate_for_indirectiont()
          {
            flag = saved;
          }
          bool &flag;
          bool saved;
        } skip_elaborate_for_indirection{
          skip_typechecking_elaborate,
          // ... nor does a member typedef: a typedef-name is a synonym
          // ([dcl.typedef]/1) and declaring it requires no complete type.
          // Instantiating it here could instantiate a class within the
          // instantiation of one of its own bases, which then kept that
          // base's partial member list (libstdc++'s basic_ios<char> naming
          // basic_ostream<char> through ostreambuf_iterator's typedef).
          is_typedef ||
            // ... nor does a member FUNCTION declaration for its return type
            // ([temp.inst]/2; typecheck_compound_declarator instantiates the
            // type of a data member, which does need it)
            (!declaration.declarators().empty() &&
             std::all_of(
               declaration.declarators().begin(),
               declaration.declarators().end(),
               [](const cpp_declaratort &d)
               {
                 // (a member function's declarator is a function_type until
                 // it is converted)
                 return d.type().id() == ID_pointer ||
                        d.type().id() == ID_frontend_pointer ||
                        d.type().id() == ID_function_type ||
                        d.type().id() == ID_code;
               }))};

        // is it tag-only?
        if(
          declaration.type().id() == ID_struct ||
          declaration.type().id() == ID_union ||
          declaration.type().id() == ID_c_enum)
          if(declaration.declarators().empty())
            declaration.type().set(ID_C_tag_only_declaration, true);

        declaration.name_anon_struct_union();
        // Per [class.mem.general]/19 and [temp.inst]/2: the type of a data
        // member must be complete at the closing `}` of the class.
        // If `typecheck_type` on the declaration's base type throws
        // *during* class body processing, the remainder of the
        // compound body loop is abandoned and the data member does
        // not register in the class scope.  That in turn causes
        // sibling method bodies to fail name lookup when
        // `typecheck_method_bodies` runs later (the classic MSVC
        // atomic_flag::_Storage failure: methods declared before the
        // data member reference it; _Storage's type `atomic<long>`
        // fails to typecheck; atomic_flag's class body is abandoned
        // with _Storage unregistered; later test_and_set's body
        // emits `symbol '_Storage' is unknown`).
        //
        // Narrow mitigation: when the type is specifically an
        // unresolved class-template specialization (cpp_name with a
        // template_args sub-element) inside a plain class body,
        // catch the failure and keep the unresolved cpp_name so the
        // declarator loop can still register the member by name.
        // Method bodies that access the member get a resolvable
        // identifier; only uses that require the concrete type fail.
        bool type_is_tpl_cpp_name = false;
        if(declaration.type().id() == ID_cpp_name)
        {
          for(const auto &sub : declaration.type().get_sub())
            if(sub.id() == ID_template_args)
            {
              type_is_tpl_cpp_name = true;
              break;
            }
        }
        if(declaration.get_bool(ID_C_trailing_return_type))
          typecheck_member_trailing_return_type(declaration);
        bool kept_unresolved_cpp_name = false;
        if(instantiation_stack.empty() && type_is_tpl_cpp_name)
        {
          const std::size_t errors_before =
            get_message_handler().get_message_count(messaget::M_ERROR);
          typet saved_type = declaration.type();
          try
          {
            typecheck_type(declaration.type());
          }
          catch(...)
          {
            get_message_handler().set_message_count(
              messaget::M_ERROR, errors_before);
            declaration.type() = saved_type; // keep unresolved cpp_name
            kept_unresolved_cpp_name = true;
          }
        }
        else if(!instantiation_stack.empty() && type_is_tpl_cpp_name)
        {
          // [temp.inst]/3 semantics applied to member-declaration
          // elaboration: a class-template specialization's body may
          // declare members whose type is a metafunction
          // specialization over the class currently being elaborated
          // (e.g. `common_type_t<duration>` in MSVC `<chrono>`'s
          // duration, or `rebind<T>` inside an allocator).  Such
          // self-references can only resolve after the enclosing
          // class is fully elaborated; substitution now would either
          // fail or recurse.
          //
          // Per [temp.inst]/3 "the implicit instantiation of a class
          // template specialization causes the implicit instantiation
          // of the declarations, but not of the definitions, of the
          // non-deleted class member functions" — i.e. the standard
          // already expects the compiler to be tolerant of incomplete
          // member declarations during class-body elaboration.
          //
          // Detect the self-reference by scanning the member's type
          // for any `cpp_name` whose base matches the current class's
          // unqualified base name.  On failure, skip the declaration;
          // a later re-elaboration pass picks it up once the
          // dependent metafunction can resolve.  This generalizes the
          // earlier duration-only mitigation (commit 2e8e74f8ed) to
          // any class whose body contains self-referential metafunction
          // specializations.
          const std::string cur = id2string(symbol.name);
          std::string cur_head = cur;
          {
            std::size_t lt = cur_head.find('<');
            if(lt != std::string::npos)
              cur_head = cur_head.substr(0, lt);
          }
          std::string cur_base = cur_head;
          {
            std::size_t pos = cur_head.rfind("::tag-");
            if(pos != std::string::npos)
              cur_base = cur_head.substr(pos + 6);
            else
            {
              pos = cur_head.rfind("::");
              if(pos != std::string::npos)
                cur_base = cur_head.substr(pos + 2);
            }
          }
          bool is_self_reference = false;
          if(!cur_base.empty())
          {
            std::function<bool(const irept &)> ref_to_self;
            ref_to_self = [&](const irept &t) -> bool
            {
              if(t.id() == ID_cpp_name)
              {
                const auto &s = t.get_sub();
                if(!s.empty() && s.front().id() == ID_name)
                {
                  const irep_idt &bn = s.front().get(ID_identifier);
                  if(!bn.empty() && id2string(bn) == cur_base)
                    return true;
                }
              }
              for(const auto &x : t.get_sub())
                if(ref_to_self(x))
                  return true;
              for(const auto &x : t.get_named_sub())
                if(ref_to_self(x.second))
                  return true;
              return false;
            };
            is_self_reference = ref_to_self(declaration.type());
          }
          if(is_self_reference)
          {
            // Per [temp.inst]/3 + [temp.deduct.general]/8: elaborate under a
            // SFINAE immediate-context guard; on failure, skip the
            // declaration and let a later pass retry.
            const typet saved_self_ref_type = declaration.type();
            try
            {
              sfinae_contextt sfinae_guard{*this};
              typecheck_type(declaration.type());
            }
            catch(...)
            {
              // [temp.inst]/2 + [dcl.typedef]: a member typedef declares
              // the member and forms the aliased type but does not require
              // the aliased template's *definition* to be instantiated -- a
              // typedef-name may denote an incomplete type.  When the alias
              // is self-referential and cannot be eagerly instantiated while
              // the enclosing class is still incomplete (e.g. libstdc++
              // vector's `typedef __normal_iterator<const_pointer, vector>
              // const_iterator;`), keep the unresolved alias so the typedef
              // NAME is still declared (lazily) and sibling members that
              // refer to it -- such as
              // `typedef reverse_iterator<const_iterator>
              // const_reverse_iterator;` -- resolve, rather than dropping it
              // and producing a spurious "symbol 'const_iterator' is
              // unknown".  Non-typedef self-references keep the previous
              // skip-and-retry behaviour -- except for a data member: the
              // class would silently lack it (its layout, its
              // initialization), so that fails the instantiation.
              if(is_typedef)
              {
                declaration.type() = saved_self_ref_type;
                kept_unresolved_cpp_name = true;
              }
              else if(std::any_of(
                        declaration.declarators().begin(),
                        declaration.declarators().end(),
                        [](const cpp_declaratort &d)
                        {
                          // as in the member loop below: a pointer may be
                          // the return type of a member function
                          return d.type().id() != ID_function_type &&
                                 d.type().id() != ID_code &&
                                 d.type().id() != ID_pointer &&
                                 d.type().id() != ID_frontend_pointer;
                        }))
              {
                if(sfinae_context_depth == 0)
                {
                  error().source_location = declaration.source_location();
                  error() << "C++ front-end could not instantiate the type "
                          << "of a data member of '" << symbol.base_name << "'"
                          << eom;
                }
                throw 0;
              }
              else
                continue;
            }
          }
          else if(is_typedef)
          {
            // Per [temp.inst]/2 and [dcl.typedef]: a member typedef
            // aliasing a class-template-id (e.g.
            // `typedef std::reverse_iterator<const_iterator>
            //  const_reverse_iterator;` in libstdc++ `basic_string`)
            // declares the member and forms the aliased type, but does
            // not require that template's *definition* to be instantiated
            // -- a typedef-name may denote an incomplete type.  Eagerly
            // instantiating the definition here can throw (at C++20 the
            // iterator-concept chain reached through `reverse_iterator`'s
            // body does); an unguarded failure abandons the rest of the
            // class body, dropping every later member including the
            // constructors.  The class is then non-conformantly
            // misclassified as a POD ([depr.meta.types]/4: a class with
            // user-declared constructors is not a POD), so e.g.
            // `std::string s("ab")` is routed to a bogus `char[]` ->
            // `basic_string` conversion instead of a constructor call.
            //
            // Recover by keeping the unresolved alias (a lazy typedef)
            // rather than dropping it: a plain skip would leave later
            // members that name the alias (e.g.
            // `const_reverse_iterator rbegin() const;`) dangling and throw
            // again, re-truncating the class.  Keeping the name lets the
            // body -- and the constructors -- complete, so the class is
            // conformantly non-POD with its full member set.  (The
            // aliased template's definition is still instantiated later,
            // on demand, when its completeness is actually required.)
            const std::size_t errors_before =
              get_message_handler().get_message_count(messaget::M_ERROR);
            const typet saved_member_type = declaration.type();
            try
            {
              typecheck_type(declaration.type());
            }
            catch(...)
            {
              get_message_handler().set_message_count(
                messaget::M_ERROR, errors_before);
              declaration.type() = saved_member_type; // keep unresolved alias
              kept_unresolved_cpp_name = true;
            }
          }
          else
          {
            typecheck_type(declaration.type());
          }
        }
        else
        {
          typecheck_type(declaration.type());
        }
        bool is_static = declaration.storage_spec().is_static();
        bool is_mutable = declaration.storage_spec().is_mutable();

        if(
          declaration.storage_spec().is_extern() ||
          declaration.storage_spec().is_register())
        {
          error().source_location = declaration.storage_spec().location();
          error() << "invalid storage class specified for field" << eom;
          throw 0;
        }

        // In C++11, 'auto' in a class member declaration indicates a
        // trailing return type (auto f() -> T). The parser stores this
        // in the storage spec. Only reject 'auto' when there are no
        // declarators (i.e., it's not a function declaration).
        if(
          declaration.storage_spec().is_auto() &&
          declaration.declarators().empty())
        {
          error().source_location = declaration.storage_spec().location();
          error() << "invalid storage class specified for field" << eom;
          throw 0;
        }

        // anonymous member?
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
          // we only allow this on struct/union types
          if(
            declaration.type().id() != ID_union_tag &&
            declaration.type().id() != ID_struct_tag)
          {
            error().source_location = declaration.type().source_location();
            error() << "member declaration does not declare anything" << eom;
            throw 0;
          }

          convert_anon_struct_union_member(declaration, access, components);

          continue;
        }

        // declarators
        for(auto &declarator : declaration.declarators())
        {
          // Skip the constructors until all the data members
          // are discovered
          if(declaration.is_destructor())
            found_dtor = true;

          if(declaration.is_constructor())
          {
            found_ctor = true;
            // [class.default.ctor]/1, [class.inhctor.init]: track whether the
            // class declares its *own* default constructor (no declared
            // parameters, or all parameters defaulted).  Used below to decide
            // whether an inherited base default constructor makes the class
            // default-constructible.
            bool all_defaulted = true;
            for(const auto &p : declarator.type().find(ID_parameters).get_sub())
            {
              if(p.find(ID_value).is_nil())
              {
                all_defaulted = false;
                break;
              }
            }
            if(all_defaulted)
              found_own_default_ctor = true;
            pin_constructor_parameter_class_names(declarator);
            continue;
          }

          // N5008 [temp.inst]/2: type-checking a member declaration during
          // class template instantiation may need a class that is not
          // complete yet (incomplete_dependency_exceptiont); unless the
          // member needs it complete, that failure is local to the member.
          if(!instantiation_stack.empty())
          {
            const std::size_t errors_before =
              get_message_handler().get_message_count(messaget::M_ERROR);
            try
            {
              typecheck_compound_declarator(
                symbol,
                declaration,
                declarator,
                components,
                access,
                is_static,
                is_typedef,
                is_mutable);
            }
            catch(const incomplete_dependency_exceptiont &)
            {
              // A DATA member of a type that cannot be completed yet: not a
              // failure of this member alone, the class cannot be completed
              // until the dependency is defined (see typecheck_compound_type).
              // A typedef, a pointer or a function declarator does not need
              // the complete type ([temp.inst]/2): its failure is local, and
              // a typedef is kept as a lazily resolved member so that the
              // members naming it (`typedef _Node *_Node_ptr;' after
              // `typedef _Rb_tree_node<_Val> _Node;' in libstdc++ 16's
              // _Node_traits) still resolve.
              if(
                !is_typedef && declarator.type().id() != ID_code &&
                declarator.type().id() != ID_function_type &&
                declarator.type().id() != ID_pointer &&
                declarator.type().id() != ID_frontend_pointer)
              {
                throw;
              }
              get_message_handler().set_message_count(
                messaget::M_ERROR, errors_before);
              // N5008 [temp.inst]/2 + [dcl.fct.def.general]/2: a member
              // FUNCTION declaration needs neither its parameter nor its return
              // types complete; the eager elaboration of a specialization named
              // there (`static const _Key &_S_key(const _Node &)' with `_Node'
              // = `_Rb_tree_node<late>' while `late' is only declared,
              // libstdc++ 16's _Rb_tree) is what failed.  Declare the member
              // without elaborating: the body, converted later, elaborates on
              // use.  Otherwise the member was left with an unresolved
              // parameter type and every call to it found no match.
              if(
                !is_typedef && (declarator.type().id() == ID_code ||
                                declarator.type().id() == ID_function_type))
              {
                const bool old_skip = skip_typechecking_elaborate;
                skip_typechecking_elaborate = true;
                try
                {
                  typecheck_compound_declarator(
                    symbol,
                    declaration,
                    declarator,
                    components,
                    access,
                    is_static,
                    is_typedef,
                    is_mutable);
                }
                catch(...)
                {
                  skip_typechecking_elaborate = old_skip;
                  throw;
                }
                skip_typechecking_elaborate = old_skip;
              }
              if(is_typedef)
              {
                register_lazy_member(
                  declaration,
                  declarator,
                  components,
                  access,
                  is_static,
                  is_typedef,
                  is_mutable);
              }
            }
          }
          else if(kept_unresolved_cpp_name)
          {
            // Phase 3 narrow producer.  The
            // existing `kept_unresolved_cpp_name` mitigation upstream
            // preserved the unresolved cpp_name on the declaration so
            // a non-typedef data-member declarator can still register.
            // Below we handle the additional case where
            // `typecheck_compound_declarator` *itself* fails — most
            // commonly on a `typedef T name;` form whose aliased
            // template type cannot be eagerly instantiated.  Without
            // recovery, the throw escapes `typecheck_compound_body`
            // and abandons the entire class scope, preventing sibling
            // members and methods from registering even when they
            // don't depend on the failing typedef.  Instead we register
            // the typedef lazily: a typedef symbol with the unresolved
            // cpp_name as its alias type, marked `ID_C_lazy_member_type`,
            // and put into the class scope.  Lookups of the typedef
            // succeed structurally; uses that need the resolved
            // template instantiation still fail but only at the use
            // site, with a localized diagnostic.
            const std::size_t errors_before =
              get_message_handler().get_message_count(messaget::M_ERROR);
            try
            {
              typecheck_compound_declarator(
                symbol,
                declaration,
                declarator,
                components,
                access,
                is_static,
                is_typedef,
                is_mutable);
            }
            catch(...)
            {
              get_message_handler().set_message_count(
                messaget::M_ERROR, errors_before);
              if(!register_lazy_member(
                   declaration,
                   declarator,
                   components,
                   access,
                   is_static,
                   is_typedef,
                   is_mutable))
              {
                throw;
              }
            }
          }
          else
          {
            typecheck_compound_declarator(
              symbol,
              declaration,
              declarator,
              components,
              access,
              is_static,
              is_typedef,
              is_mutable);
          }
        }
      }
      else if(it->id() == "cpp-public")
        access = ID_public;
      else if(it->id() == "cpp-private")
        access = ID_private;
      else if(it->id() == "cpp-protected")
        access = ID_protected;
      else if(it->id() == ID_cpp_using)
      {
        cpp_usingt &cpp_using =
          static_cast<cpp_usingt &>(static_cast<irept &>(*it));
        // Skip using declarations for conversion operators (e.g.,
        // using Base::operator T;) as these are not yet supported.
        bool has_operator = false;
        for(const auto &sub : cpp_using.name().get_sub())
        {
          if(sub.id() == ID_operator)
          {
            has_operator = true;
            break;
          }
        }
        if(has_operator)
        {
          // using Base::operator X — import operator from base class.
          // Resolve the base class and copy matching operator components
          // into the derived class.
          try
          {
            convert(cpp_using);
            // [namespace.udecl]/16: the named member is accessible with the
            // access of the using-declaration (`using B::operator int;' in
            // the public part of a class with a private base B), as for
            // the other members below.  Its base name is the one the
            // resolver forms for the conversion-function-id.
            irep_idt operator_base_name;
            {
              cpp_save_scopet saved_scope(cpp_scopes);
              cpp_typecheck_resolvet resolver(*this);
              cpp_template_args_non_tct template_args;
              resolver.resolve_scope(
                cpp_using.name(), operator_base_name, template_args);
            }
            for(auto &comp : components)
            {
              if(
                comp.get_bool(ID_from_base) &&
                comp.get_base_name() == operator_base_name)
              {
                comp.set_access(access);
              }
            }
          }
          catch(...)
          {
            // Operator import failed (e.g., base class not fully
            // instantiated in CRTP patterns). Silently skip.
          }
        }
        else
        {
          // C++11 inheriting constructors: using Base::Base;
          // Detect if this refers to a base class constructor and skip
          // the normal convert() path which fails on constructor lookup.
          bool is_inheriting_ctor = false;
          // The matched base's tag (empty when not an inheriting-
          // constructor using-declaration).
          irep_idt inhctor_base_tag;
          const auto &name_sub = cpp_using.name().get_sub();
          if(name_sub.size() >= 3)
          {
            const irep_idt &last_name = name_sub.back().get(ID_identifier);
            for(const auto &base : to_struct_type(symbol.type).bases())
            {
              const symbolt &base_sym = lookup(to_struct_tag_type(base.type()));
              if(base_sym.base_name == last_name)
              {
                is_inheriting_ctor = true;
                inhctor_base_tag = base_sym.name;
                break;
              }
            }
            // N5008 [namespace.udecl]/1 + [class.qual]/1: `using B::B;`
            // names the constructor when the terminal name names the
            // QUALIFIER's class -- and the qualifier may spell the base
            // through an ALIAS TEMPLATE (libc++'s
            // `using __perfect_forward<...>::__perfect_forward;`, where
            // __perfect_forward is an alias for __perfect_forward_impl).
            // The textual comparison above misses that; resolve the
            // qualifier to a type and compare CLASS IDENTITY with the
            // bases instead.
            // [class.qual]/1 gate: the terminal name must spell the
            // SAME name as the qualifier's last identifier (the class
            // name or the alias spelling that names it) -- otherwise
            // this is an ordinary member using-declaration
            // (`using _Base::_M_impl;`), not constructor inheritance.
            irep_idt qualifier_last_id;
            for(std::size_t qi = 0; qi + 2 < name_sub.size(); ++qi)
              if(name_sub[qi].id() == ID_name)
                qualifier_last_id = name_sub[qi].get(ID_identifier);
            if(!is_inheriting_ctor && qualifier_last_id == last_name)
            {
              cpp_namet qualifier;
              qualifier.get_sub().assign(name_sub.begin(), name_sub.end() - 2);
              exprt resolved;
              try
              {
                cpp_typecheck_fargst no_fargs;
                cpp_save_scopet save_scope(cpp_scopes);
                cpp_typecheck_resolvet resolver(*this);
                resolved = resolver.resolve(
                  qualifier,
                  cpp_typecheck_resolvet::wantt::TYPE,
                  no_fargs,
                  /*fail_with_exception=*/false);
              }
              catch(...)
              {
                resolved.make_nil();
              }
              if(
                resolved.id() == ID_type &&
                resolved.type().id() == ID_struct_tag)
              {
                const irep_idt q_tag =
                  to_struct_tag_type(resolved.type()).get_identifier();
                for(const auto &base : to_struct_type(symbol.type).bases())
                {
                  if(to_struct_tag_type(base.type()).get_identifier() == q_tag)
                  {
                    is_inheriting_ctor = true;
                    inhctor_base_tag = q_tag;
                    break;
                  }
                }
              }
            }
          }
          if(!is_inheriting_ctor)
          {
            convert(cpp_using);

            // [namespace.udecl]/16: a using-declaration that names an
            // inherited member makes that member accessible in the
            // derived class with the access of the using-declaration,
            // independent of the member's access in the base.  Adjust the
            // access of the corresponding inherited (from_base)
            // component(s) so member-access checking honours it -- e.g.
            // binary_exprt's public `using exprt::op0;` republishes the
            // protected exprt::op0 as public.
            if(cpp_using.name().is_qualified() && !name_sub.empty())
            {
              const irep_idt &member_name = name_sub.back().get(ID_identifier);
              if(!member_name.empty())
              {
                for(auto &comp : components)
                {
                  if(
                    comp.get_bool(ID_from_base) &&
                    comp.get_base_name() == member_name)
                  {
                    comp.set_access(access);
                  }
                }
              }
            }
          }
          else
          {
            // Import base class constructors as derived class constructors.
            // N5008 [class.default.ctor]/1, [namespace.udecl]/2: they are
            // inherited, not user-declared constructors of this class, so
            // they do not suppress its implicit default constructor
            // (found_ctor stays as it is).
            // [dcl.init.aggr]/1 (C++17): a class with inherited constructors is
            // not an aggregate; record this so cpp_constructor does not fall
            // back to aggregate initialization (which would drop the
            // constructor arguments).
            symbol.type.set("has_inherited_constructor", true);
            for(const auto &base : to_struct_type(symbol.type).bases())
            {
              const symbolt &base_sym = lookup(to_struct_tag_type(base.type()));
              if(base_sym.name != inhctor_base_tag)
                continue;
              for(const auto &comp : to_struct_type(base_sym.type).components())
              {
                if(comp.type().id() != ID_code)
                  continue;
                // N5008 [namespace.udecl]/2, [class.inhctor.init]: `using
                // B::B' names the constructors OF B; the base's components
                // also hold the constructors of B's own bases (copied in
                // from_base), which are not inherited -- `propt(const propt
                // &)' became a `derived(const propt &) : B(p)' that matched
                // no constructor of B ("found no match for symbol 'B'";
                // CBMC's own satcheck_minisat_no_simplifiert, dog-fooding)
                if(comp.get_bool(ID_from_base))
                  continue;
                const code_typet &ctor_type = to_code_type(comp.type());
                if(ctor_type.return_type().id() != ID_constructor)
                  continue;
                // A base default constructor is inherited ([namespace.udecl]/2)
                // and per [class.inhctor.init] initializing the derived object
                // with it is exactly a defaulted default constructor of the
                // derived class; record it and synthesize that below.  Base
                // copy/move constructors are excluded from the candidate set
                // ([over.match.funcs.general]/9), so they are skipped entirely.
                if(ctor_type.parameters().size() <= 1)
                {
                  inherited_default_ctor = true;
                  continue;
                }
                // N5008 [over.match.funcs.general]/9: an inherited
                // constructor whose first parameter is `reference to cv P'
                // is excluded for a single argument when C (the base) is
                // reference-related to P and P to the derived class D -- the
                // base's copy/move constructors.  A constructor from a
                // reference to an unrelated class (`tb(const traits &)',
                // libstdc++'s _RegexTranslator) is inherited.
                if(
                  ctor_type.parameters().size() == 2 &&
                  ctor_type.parameters()[1].type().id() == ID_pointer &&
                  is_reference(ctor_type.parameters()[1].type()))
                {
                  typet p = to_reference_type(ctor_type.parameters()[1].type())
                              .base_type();
                  p.remove(ID_C_constant);
                  p.remove(ID_C_volatile);
                  if(
                    p.id() == ID_struct_tag &&
                    to_struct_tag_type(p).get_identifier() == base_sym.name)
                  {
                    continue;
                  }
                }
                if(!ctor_type.has_ellipsis())
                {
                  inherited_ctors.emplace_back(
                    access,
                    inherited_constructor_declaration(
                      symbol, base, base_sym, ctor_type));
                  continue;
                }
                // Create a derived-class constructor component that
                // mirrors the base constructor
                struct_typet::componentt new_comp = comp;
                new_comp.set(ID_from_base, false);
                new_comp.set(ID_access, access);
                new_comp.set_base_name(symbol.base_name);
                components.push_back(new_comp);
              }

              // [namespace.udecl]/2 inherits the base's constructor *templates*
              // as well (e.g. a forwarding constructor `template<class... A>
              // B(tag_t, A...)`).  They are not components of the base's struct
              // type; they live in the base's scope as TEMPLATE ids named after
              // the base.  Register them in the derived class's scope under the
              // derived class's name, so constructor overload resolution finds
              // and instantiates them ([class.inhctor.init]: the base subobject
              // is then initialized by the selected base constructor).
              {
                auto base_scope_it = cpp_scopes.id_map.find(base_sym.name);
                if(base_scope_it != cpp_scopes.id_map.end())
                {
                  auto &base_scope =
                    static_cast<cpp_scopet &>(*base_scope_it->second);
                  const auto tmpl_results = base_scope.lookup(
                    base_sym.base_name,
                    cpp_scopet::SCOPE_ONLY,
                    cpp_idt::id_classt::TEMPLATE);
                  for(const auto *tmpl_id : tmpl_results)
                  {
                    cpp_idt &new_id =
                      cpp_scopes.current_scope().insert(symbol.base_name);
                    new_id.id_class = cpp_idt::id_classt::TEMPLATE;
                    new_id.identifier = tmpl_id->identifier;
                    new_id.is_member = true;
                  }
                }
              }
              break;
            }
          }
        }
      }
      else
      {
      }
    }
    catch(const incomplete_dependency_exceptiont &)
    {
      // A data member of a type that cannot be completed yet: the class
      // cannot be completed until the dependency is defined (see
      // typecheck_compound_type).  A typedef, pointer or function member
      // does not need the complete type ([temp.inst]/2): local failure.
      if(instantiation_stack.empty())
        throw;
      bool data_member = false;
      if(it->id() == ID_cpp_declaration)
      {
        const cpp_declarationt &declaration = to_cpp_declaration(*it);
        if(!declaration.is_typedef())
        {
          for(const auto &d : declaration.declarators())
          {
            if(
              d.type().id() != ID_code && d.type().id() != ID_function_type &&
              d.type().id() != ID_pointer &&
              d.type().id() != ID_frontend_pointer)
            {
              data_member = true;
            }
          }
        }
      }
      if(data_member)
        throw;
      get_message_handler().set_message_count(
        messaget::M_ERROR, member_errors_before);
    }
    catch(...)
    {
      // N5008 [temp.inst]/3: the implicit instantiation of a class template
      // specialization instantiates the declarations of its members, and a
      // member declaration that cannot be formed makes the program
      // ill-formed -- it is not a substitution failure of the member alone
      // ([temp.deduct.general]/8 concerns the immediate context of a
      // deduction).  Dropping the member and going on hid the error, and a
      // use of the member then failed (or found another declaration).  A
      // failure that has not been reported is reported here.
      if(
        !instantiation_stack.empty() && sfinae_context_depth == 0 &&
        get_message_handler().get_message_count(messaget::M_ERROR) ==
          member_errors_before)
      {
        irep_idt member;
        source_locationt location = it->source_location();
        if(it->id() == ID_cpp_declaration)
        {
          const cpp_declarationt &declaration = to_cpp_declaration(*it);
          if(!declaration.declarators().empty())
          {
            const cpp_namet &name = declaration.declarators().front().name();
            member = name.get_base_name();
            if(location.is_nil() || location.get_line().empty())
              location = name.source_location();
          }
        }
        show_instantiation_stack(error());
        error().source_location = location;
        error() << "cannot instantiate the declaration of member '" << member
                << "' of " << symbol.base_name << eom;
      }
      throw;
    }
  }

  // Itanium C++ ABI 2.4 II.3: the virtual bases follow the non-virtual
  // part (bases and own members).  A class with virtual bases is dynamic:
  // it has a virtual pointer even without virtual functions (its own, or
  // the primary base's), and its vtable carries the offsets of its
  // virtual bases (`@vbase_offset::<V>', 2.5.2), which a cast or a member
  // access through a pointer to this class reads at run time -- where a
  // virtual base lies depends on the most derived object.
  if(symbol.type.id() == ID_struct)
  {
    struct_typet &struct_type = to_struct_type(symbol.type);
    std::list<irep_idt> vbase_ids;
    get_virtual_bases(struct_type, vbase_ids);
    if(!vbase_ids.empty())
    {
      // the virtual bases' components (added with the bases, see
      // typecheck_compound_bases) go behind the non-virtual part
      std::stable_partition(
        components.begin(),
        components.end(),
        [](const struct_typet::componentt &c)
        { return c.get(ID_C_virtual_base).empty(); });

      const irep_idt vt_name = ensure_virtual_table(symbol, components);
      struct_typet &vt_struct =
        to_struct_type(symbol_table.get_writeable_ref(vt_name).type);
      for(const irep_idt &vbase_id : vbase_ids)
      {
        const irep_idt entry_name =
          id2string(vt_name) + "::@vbase_offset::" + id2string(vbase_id);
        bool present = false;
        for(const auto &c : vt_struct.components())
          if(c.get_name() == entry_name)
            present = true;
        if(present)
          continue;
        struct_typet::componentt entry(entry_name, pointer_diff_type());
        entry.set_base_name("@vbase_offset::" + id2string(vbase_id));
        entry.set_pretty_name(entry.get_base_name());
        entry.set(ID_access, ID_public);
        entry.set(ID_C_virtual_base, vbase_id);
        entry.add_source_location() = symbol.location;
        vt_struct.components().push_back(entry);
      }
    }
  }

  if(found_dtor)
    select_prospective_destructor(components);

  // Add the default dtor, if needed
  // (we have to do the destructor before building the virtual tables,
  //  as the destructor may be virtual!)

  if(
    (found_ctor || !cpp_is_pod(symbol.type) ||
     symbol.type.get_bool("has_inherited_constructor")) &&
    !found_dtor)
  {
    // build declaration
    cpp_declarationt dtor;
    default_dtor(symbol, dtor);

    typecheck_compound_declarator(
      symbol,
      dtor,
      dtor.declarators()[0],
      components,
      ID_public,
      false,
      false,
      false);
  }

  implicit_exception_specifications(symbol);

  // set up virtual tables before doing the constructors
  if(symbol.type.id() == ID_struct)
  {
    do_virtual_table(symbol);
    do_repeated_subobject_virtual_tables(symbol);
  }

  // [class.default.ctor]/1: an implicit default constructor exists when the
  // class has no user-declared constructor.  In addition, a base default
  // constructor inherited by a using-declaration makes the class default-
  // constructible even when other constructors are user-declared; per
  // [class.inhctor.init] initialization by it is exactly a defaulted default
  // constructor of this class (the base subobject is initialized by the
  // inherited constructor, everything else default-initializes), so
  // synthesizing the defaulted default constructor models it precisely.  The
  // class's own default constructor, if any, takes precedence.
  // [dcl.init.aggr]/1.1: a class with inherited constructors is not an
  // aggregate, so even a POD-like one is initialized by its constructors
  // and needs the implicitly declared default constructor
  // ([namespace.udecl]/2: `using B::B;' declares none of its own).
  if(
    (!found_ctor || (inherited_default_ctor && !found_own_default_ctor)) &&
    (!cpp_is_pod(symbol.type) ||
     symbol.type.get_bool("has_inherited_constructor")))
  {
    // C++11: the default constructor is implicitly deleted if any
    // non-static data member is a reference type.
    bool has_reference_member = false;
    for(const auto &c : to_struct_union_type(symbol.type).components())
    {
      if(
        !c.get_bool(ID_from_base) && !c.get_bool(ID_is_type) &&
        !c.get_bool(ID_is_static) && c.type().id() == ID_pointer &&
        c.type().get_bool(ID_C_reference))
      {
        has_reference_member = true;
        break;
      }
    }

    // [class.default.ctor]/2.3: it is also defined as deleted when a
    // direct base, or a non-static data member of class type without a
    // default member initializer, has no usable default constructor.
    // Deletion is a property of the declaration; the definition is only
    // made when odr-used ([dcl.fct.def.default]/5), so decide it here
    // (`struct D2 : B {}' with only `B(int)': __is_constructible(D2) is
    // false).  Not declaring the constructor is how the deletion is
    // represented, as for a reference member above.
    const bool subobject_without_default_ctor =
      !has_reference_member && symbol.type.id() == ID_struct &&
      has_subobject_without_default_constructor(to_struct_type(symbol.type));

    if(!has_reference_member && !subobject_without_default_ctor)
    {
      // it's public!
      exprt cpp_public("cpp-public");
      body.add_to_operands(std::move(cpp_public));

      // build declaration
      cpp_declarationt ctor;
      default_ctor(symbol.type.source_location(), symbol.base_name, ctor);
      body.add_to_operands(std::move(ctor));
    }
  }

  for(auto &inherited : inherited_ctors)
  {
    body.add_to_operands(exprt{"cpp-" + id2string(inherited.first)});
    body.add_to_operands(std::move(inherited.second));
  }

  // Reset the access type
  access = type.default_access();

  // All the data members are now known.
  // We now deal with the constructors that we are given.
  Forall_operands(it, body)
  {
    if(it->id() == ID_cpp_declaration)
    {
      cpp_declarationt &declaration = to_cpp_declaration(*it);

      if(!declaration.is_constructor())
        continue;

      // N5008 [temp.mem]/1, [over.match.funcs.general]/8: a constructor
      // TEMPLATE is a template, registered by the first pass
      // (convert_template_declaration); its specializations are the overload
      // candidates.  It is not also an ordinary constructor of the class: such
      // a copy is preferred over every template ([over.match.best.general]/2.4)
      // and bypasses the template's constraints -- libstdc++ pair's two
      // SFINAE-constrained default constructors, one of which became a
      // non-template `pair()'.
      if(declaration.is_template())
        continue;

      for(auto &declarator : declaration.declarators())
      {
#if 0
        irep_idt ctor_base_name=
          declarator.name().get_base_name();
#endif

        if(
          declarator.value().is_not_nil() &&
          to_code(declarator.value()).get_statement() != ID_cpp_delete)
        {
          if(declarator.find(ID_member_initializers).is_nil())
            declarator.set(ID_member_initializers, ID_member_initializers);

          if(type.id() == ID_union)
          {
            check_member_initializers(
              {}, type.components(), declarator.member_initializers());
          }
          else
          {
            check_member_initializers(
              to_struct_type(type).bases(),
              type.components(),
              declarator.member_initializers(),
              type.get(ID_name),
              type.get_bool(ID_template_class_instance));
          }

          full_member_initialization(type, declarator.member_initializers());
        }

        // N5008 [namespace.udecl]/11: a constructor of this class with the
        // parameter-type-list of an inherited one hides it
        if(
          declaration.get_bool("#inherited_constructor") &&
          inherited_constructor_is_hidden(declarator, symbol.name, components))
        {
          continue;
        }

        // Finally, we typecheck the constructor with the
        // full member-initialization list
        // Shall all be false
        bool is_static = declaration.storage_spec().is_static();
        bool is_mutable = declaration.storage_spec().is_mutable();
        bool is_typedef = declaration.is_typedef();

        typecheck_compound_declarator(
          symbol,
          declaration,
          declarator,
          components,
          access,
          is_static,
          is_typedef,
          is_mutable);
      }
    }
    else if(it->id() == "cpp-public")
      access = ID_public;
    else if(it->id() == "cpp-private")
      access = ID_private;
    else if(it->id() == "cpp-protected")
      access = ID_protected;
    else
    {
    }
  }

  if(!cpp_is_pod(symbol.type))
  {
    // N5008 [class.copy.ctor]/8, [class.copy.assign]/4: a move constructor
    // and a move assignment operator are implicitly declared iff the class
    // has no user-declared copy constructor, copy assignment operator, move
    // constructor, move assignment operator or destructor.  Without them a
    // class holding a move-only member (std::unique_ptr, a type with a
    // deleted copy constructor) could not be returned or assigned from an
    // rvalue: the implicit COPY was selected and its member copy was
    // deleted ("member 'goto_programt::goto_programt(...)' is not
    // accessible"; CBMC's own clean_expr_resultt, dog-fooding).
    // Declared here only for a class with a base or member of a class that
    // has a move constructor (declared, or implicitly declared by this
    // rule): for all other classes the memberwise move initializes each
    // subobject exactly as the implicit copy constructor does (a scalar is
    // copied, a class without a move constructor is copied by its copy
    // constructor, [class.copy.ctor]/14 with [over.match.ctor]), so the
    // implicit copy constructor serves for it, and the existing overload
    // resolution, constant evaluation and library constraints rely on that.
    // Previously only a MOVE-ONLY subobject counted: a member with a
    // throwing copy and a non-throwing move constructor was copied by
    // `Holder(std::move(a))' (cpp11_implicit_move_constructor_moves_members).
    bool subobject_has_move_constructor = false;
    if(symbol.type.id() == ID_struct)
    {
      const auto has_move_constructor = [this](const typet &t)
      {
        typet element = t;
        while(element.id() == ID_array)
          element = to_array_type(element).element_type();
        if(element.id() != ID_struct_tag)
          return false;
        const symbolt *s =
          symbol_table.lookup(to_struct_tag_type(element).get_identifier());
        if(
          s == nullptr || s->type.id() != ID_struct ||
          to_struct_type(s->type).is_incomplete())
        {
          return false;
        }
        // a move constructor that is not deleted (a deleted function is a
        // component without access): with a deleted one, the defaulted move
        // constructor would be defined as deleted and ignored by overload
        // resolution ([class.copy.ctor]/10 and note 4), so the copy
        // constructor serves
        for(const auto &c : to_struct_type(s->type).components())
        {
          if(
            c.type().id() != ID_code || c.get_bool(ID_from_base) ||
            to_code_type(c.type()).return_type().id() != ID_constructor ||
            c.get(ID_access) == ID_noaccess)
          {
            continue;
          }
          const auto &parameters = to_code_type(c.type()).parameters();
          if(
            parameters.size() >= 2 &&
            is_rvalue_reference(parameters[1].type()) &&
            to_reference_type(parameters[1].type())
                .base_type()
                .get(ID_identifier) == s->name)
          {
            return true;
          }
        }
        return false;
      };
      for(const auto &b : to_struct_type(symbol.type).bases())
        if(has_move_constructor(b.type()))
          subobject_has_move_constructor = true;
      for(const auto &c : to_struct_type(symbol.type).components())
      {
        if(
          !c.get_bool(ID_from_base) && !c.get_bool(ID_is_static) &&
          !c.get_bool(ID_is_type) && c.type().id() != ID_code &&
          has_move_constructor(c.type()))
        {
          subobject_has_move_constructor = true;
        }
      }
    }
    const bool declare_implicit_move =
      subobject_has_move_constructor && !find_cpctor(symbol) &&
      !find_assignop(symbol) && !find_mvctor(symbol) && !found_dtor;

    // Add the default copy constructor
    struct_typet::componentt component;

    if(!find_cpctor(symbol))
    {
      // build declaration
      cpp_declarationt cpctor;
      default_cpctor(symbol, cpctor);
      CHECK_RETURN(cpctor.declarators().size() == 1);

      exprt value(ID_cpp_not_typechecked);
      value.copy_to_operands(cpctor.declarators()[0].value());
      cpctor.declarators()[0].value() = value;

      typecheck_compound_declarator(
        symbol,
        cpctor,
        cpctor.declarators()[0],
        components,
        ID_public,
        false,
        false,
        false);
    }

    // Add the default assignment operator
    if(!find_assignop(symbol))
    {
      // build declaration
      cpp_declarationt assignop;
      default_assignop(symbol, assignop);
      CHECK_RETURN(assignop.declarators().size() == 1);

      // The value will be typechecked only if the operator
      // is actually used
      cpp_declaratort declarator;
      assignop.declarators().push_back(declarator);
      assignop.declarators()[0].value() = exprt(ID_cpp_not_typechecked);

      const std::size_t components_before = components.size();
      typecheck_compound_declarator(
        symbol,
        assignop,
        assignop.declarators()[0],
        components,
        ID_public,
        false,
        false,
        false);

      // N5008 [class.copy.assign]/7: the defaulted copy assignment operator
      // is defined as deleted if X has a non-static data member of const
      // non-class type or of reference type, or a direct base class whose
      // copy assignment operator is deleted.  It was declared usable, so a
      // requires-expression over it (libstdc++ 11's assignable_from for
      // pair<const K, V>, whose base __pair_base deletes its operator=) was
      // satisfied and defining it failed ("has inaccessible copy assignment
      // operator").  A deleted function is a component without access.
      if(
        components.size() > components_before &&
        symbol.type.id() == ID_struct &&
        implicit_copy_assignment_is_deleted(to_struct_type(symbol.type)))
      {
        components.back().set(ID_access, ID_noaccess);
        // and has no definition (as for `= delete', see
        // typecheck_compound_declarator)
        symbol_table.get_writeable_ref(components.back().get_name())
          .value.make_nil();
      }
    }

    if(declare_implicit_move)
    {
      // the move constructor: memberwise moves ([class.copy.ctor]/14),
      // defined only if used
      cpp_declarationt mvctor;
      default_cpctor(symbol, mvctor, "ref", true);
      CHECK_RETURN(mvctor.declarators().size() == 1);
      make_move_parameter(mvctor.declarators()[0]);
      exprt value(ID_cpp_not_typechecked);
      value.copy_to_operands(mvctor.declarators()[0].value());
      mvctor.declarators()[0].value() = value;
      typecheck_compound_declarator(
        symbol,
        mvctor,
        mvctor.declarators()[0],
        components,
        ID_public,
        false,
        false,
        false);

      // the move assignment operator ([class.copy.assign]/12)
      cpp_declarationt mvassign;
      default_assignop(symbol, mvassign);
      CHECK_RETURN(mvassign.declarators().size() == 1);
      make_move_parameter(mvassign.declarators()[0]);
      cpp_declaratort declarator;
      mvassign.declarators().push_back(declarator);
      mvassign.declarators()[0].value() = exprt(ID_cpp_not_typechecked);
      typecheck_compound_declarator(
        symbol,
        mvassign,
        mvassign.declarators()[0],
        components,
        ID_public,
        false,
        false,
        false);
    }
  }

  // clean up!
  symbol.type.remove(ID_body);

  // Class layout ([class.mem], [class.bit], [dcl.align], [expr.sizeof]):
  // every class and union is laid out with the alignment padding of the
  // platform ABI (System V / Itanium C++ ABI, as GCC and Clang do) by the
  // same add_padding() the C front end uses: bit-field runs are completed
  // to allocation units, members are placed at their alignment, alignas /
  // __attribute__((aligned)) / packed / #pragma pack are honoured, and the
  // object is padded up to its alignment.  sizeof and offsetof then agree
  // with the native compiler, and byte-level reasoning (pointer casts,
  // memcpy, unions) sees the real layout.  Every struct VALUE the front end
  // builds carries the padding components (zero_struct_value /
  // set_struct_member_value), and every site that treats components as
  // user-visible data members skips is_padding() ones.
  //
  // A class with base classes is laid out over its flattened components:
  // the base subobjects first (marked ID_C_base_alignment on their first
  // component, tail padding of a non-POD base dropped -- see
  // cpp_typecheck_bases.cpp), then the class's own members; this
  // approximates the Itanium base-subobject layout.
  //
  // Applied once the component list is final, restricted to a class that is
  // not already padded (idempotent across any re-entry) and whose data
  // members all have a known size (a dependent template member has none --
  // and each instantiation re-typechecks the body from the parse tree, so
  // the concrete instance is padded in its own right).
  //
  // A flexible array member (C11 6.7.2.1/18, a GNU extension in C++; glibc's
  // struct cmsghdr) contributes no size, as in the C front end: the last
  // data member of incomplete array type becomes a zero-length array, so
  // that `sizeof(struct cmsghdr)' has a value.
  if(symbol.type.id() == ID_struct || symbol.type.id() == ID_union)
  {
    auto &components = to_struct_union_type(symbol.type).components();
    for(auto it = components.rbegin(); it != components.rend(); ++it)
    {
      if(
        it->type().id() == ID_code || it->get_bool(ID_is_static) ||
        it->get_bool(ID_is_type) || it->get_is_padding())
      {
        continue;
      }
      if(
        it->type().id() == ID_array &&
        to_array_type(it->type()).is_incomplete() &&
        !it->get_bool(ID_from_base))
      {
        to_array_type(it->type()).size() = from_integer(0, c_index_type());
        it->type().set(ID_C_flexible_array_member, true);
      }
      break;
    }
  }
  if(symbol.type.id() == ID_union)
  {
    union_typet &union_type = to_union_type(symbol.type);
    const namespacet ns(symbol_table);
    bool already_padded = false;
    bool all_sizes_known = true;
    for(const auto &c : union_type.components())
    {
      if(c.get_is_padding())
        already_padded = true;
      else if(
        c.type().id() != ID_code && !c.get_bool(ID_is_static) &&
        !c.get_bool(ID_is_type) &&
        !pointer_offset_bits(c.type(), ns).has_value())
        all_sizes_known = false;
    }
    if(!already_padded && all_sizes_known)
    {
      // as for classes below: a union is a non-POD when a member is
      // (GCC's packed rule), and an EMPTY union is a one-byte object
      if(!cpp_is_pod(union_type))
        union_type.set(ID_C_non_pod, true);
      bool has_storage = false;
      for(const auto &c : union_type.components())
      {
        if(
          c.type().id() != ID_code && !c.get_bool(ID_is_static) &&
          !c.get_bool(ID_is_type) && !c.get_is_padding() &&
          !(c.type().id() == ID_c_bit_field &&
            to_c_bit_field_type(c.type()).get_width() == 0))
        {
          has_storage = true;
          break;
        }
      }
      if(!has_storage)
      {
        struct_typet::componentt empty_byte(
          "$empty", unsignedbv_typet(config.ansi_c.char_width));
        empty_byte.set_is_padding(true);
        union_type.components().push_back(std::move(empty_byte));
      }
      add_padding(union_type, ns);
    }
  }
  else if(symbol.type.id() == ID_struct)
  {
    struct_typet &struct_type = to_struct_type(symbol.type);

    // Itanium C++ ABI 2.4 II.1: a dynamic class without a primary base
    // (no non-virtual dynamic base) has its virtual pointer at offset 0,
    // before any base subobject and any data member -- wherever the first
    // virtual function is declared in the class body.  The pointer
    // component was appended where that declaration was met (`struct A {
    // int a; virtual int f(); }' had `a' at 0).  A class whose base is
    // dynamic shares that base's vptr in the ABI; we keep a separate
    // pointer for it (a known divergence, see the notes), so only the
    // root case is moved.
    {
      auto &components = struct_type.components();
      bool has_base_vtptr = false;
      auto own_vtptr = components.end();
      for(auto it = components.begin(); it != components.end(); ++it)
      {
        if(!it->get_bool(ID_is_vtptr))
          continue;
        // a virtual base's pointer is not in the non-virtual part
        if(it->get_bool(ID_from_base) && it->get(ID_C_virtual_base).empty())
          has_base_vtptr = true;
        else if(!it->get_bool(ID_from_base) && own_vtptr == components.end())
          own_vtptr = it;
      }
      if(!has_base_vtptr && own_vtptr != components.end())
      {
        struct_typet::componentt vtptr = *own_vtptr;
        components.erase(own_vtptr);
        components.insert(components.begin(), std::move(vtptr));
      }
    }

    {
      const namespacet ns(symbol_table);
      bool already_padded = false;
      bool all_sizes_known = true;
      bool has_explicit_alignment =
        struct_type.find(ID_C_alignment).is_not_nil();
      for(const auto &c : struct_type.components())
      {
        // padding flattened in from a (padded) base subobject does not mean
        // THIS class has been laid out: its own members still follow
        if(c.get_is_padding())
          already_padded = already_padded || !c.get_bool(ID_from_base);
        else if(
          c.type().id() != ID_code && !c.get_bool(ID_is_static) &&
          !c.get_bool(ID_is_type) &&
          !pointer_offset_bits(c.type(), ns).has_value())
          all_sizes_known = false;
        if(!c.get_bool(ID_is_static) && !c.get_bool(ID_is_type))
        {
          // the member's own alignment specifier, or that of its class
          // type (`struct { ... } __attribute__((aligned(16)))' as a
          // member is placed on a 16-byte boundary and pads the struct)
          const typet *element = &c.type();
          while(element->id() == ID_array)
            element = &to_array_type(*element).element_type();
          if(
            c.type().find(ID_C_alignment).is_not_nil() ||
            element->find(ID_C_alignment).is_not_nil())
          {
            has_explicit_alignment = true;
          }
          else if(
            (element->id() == ID_struct_tag || element->id() == ID_union_tag) &&
            ns.follow_tag(to_struct_or_union_tag_type(*element))
              .find(ID_C_alignment)
              .is_not_nil())
          {
            has_explicit_alignment = true;
          }
        }
      }
      if(!already_padded && all_sizes_known)
      {
        // GCC and Clang ignore `packed' for a member whose type is a
        // non-POD class ("ignoring packed attribute because of unpacked
        // non-POD field"): record POD-ness for the layout of enclosing
        // packed structs (padding.cpp).
        if(!cpp_is_pod(struct_type))
          struct_type.set(ID_C_non_pod, true);
        // N5008 [class.pre]/7 (and [intro.object]/8): a complete object of
        // class type has a nonzero size; an empty class is one byte (more when
        // over-aligned, add_padding pads it up).  The byte is a padding
        // component, so the class has a real object with an address and an
        // empty MEMBER occupies its byte; an empty BASE subobject is folded
        // away on flattening (cpp_typecheck_bases.cpp).  sizeof used to
        // special-case the zero-sized object to report 1.
        make_empty_potentially_overlapping_members_zero_sized(struct_type);
        bool has_storage = false;
        for(const auto &c : struct_type.components())
        {
          // (a zero-width bit-field occupies no storage either, [class.bit]/2,
          // nor does an empty potentially-overlapping member)
          if(
            c.type().id() != ID_code && !c.get_bool(ID_is_static) &&
            !c.get_bool(ID_is_type) && !c.get_is_padding() &&
            c.find("#nua_type").is_nil() &&
            !(c.type().id() == ID_c_bit_field &&
              to_c_bit_field_type(c.type()).get_width() == 0))
          {
            has_storage = true;
            break;
          }
        }
        if(!has_storage)
        {
          struct_typet::componentt empty_byte(
            "$empty", unsignedbv_typet(config.ansi_c.char_width));
          empty_byte.set_is_padding(true);
          struct_type.components().push_back(std::move(empty_byte));
        }
        // GCC (cp/class.cc check_field_decls): a packed class with a data
        // member of unpacked non-POD class type "cannot be packed" -- the
        // other members are still packed individually, but the class is no
        // longer a packed type: used as a member of another packed struct it
        // is aligned naturally (clang differs; `packed' is a GNU extension,
        // GCC is the reference).
        if(struct_type.get_bool(ID_C_packed))
        {
          for(const auto &c : struct_type.components())
          {
            if(
              c.type().id() == ID_code || c.get_bool(ID_is_static) ||
              c.get_bool(ID_is_type) || c.get_bool(ID_from_base) ||
              c.get_is_padding())
              continue;
            const typet *t = &c.type();
            while(t->id() == ID_array)
              t = &to_array_type(*t).element_type();
            // (the member's own `packed' attribute does not help: GCC looks
            // at the member's TYPE)
            if(t->id() != ID_struct_tag)
              continue;
            const struct_typet &member_struct =
              follow_tag(to_struct_tag_type(*t));
            if(
              member_struct.get_bool(ID_C_non_pod) &&
              !member_struct.get_bool(ID_C_packed))
            {
              struct_type.set(ID_C_packed_cancelled, true);
              break;
            }
          }
        }
        add_padding(struct_type, ns);
        place_empty_potentially_overlapping_members(struct_type, ns);
        // The padding placed in front of or among the virtual bases (and the
        // class's tail padding) is not part of the non-virtual part either:
        // mark every padding component after the last non-virtual-part
        // storage component so that flattening this class as a base copies
        // only its non-virtual part (dsize, Itanium C++ ABI 2.4).
        {
          auto &comps = struct_type.components();
          std::size_t last_nv = 0;
          bool any_nv = false;
          for(std::size_t i = 0; i < comps.size(); ++i)
          {
            const auto &c = comps[i];
            if(
              c.type().id() != ID_code && !c.get_bool(ID_is_static) &&
              !c.get_bool(ID_is_type) && !c.get_is_padding() &&
              c.get(ID_C_virtual_base).empty())
            {
              last_nv = i;
              any_nv = true;
            }
          }
          bool has_vbase_components = false;
          for(const auto &c : comps)
            if(!c.get(ID_C_virtual_base).empty())
              has_vbase_components = true;
          if(has_vbase_components)
          {
            for(std::size_t i = any_nv ? last_nv + 1 : 0; i < comps.size(); ++i)
            {
              if(
                comps[i].get_is_padding() &&
                comps[i].get(ID_C_virtual_base).empty())
                comps[i].set(ID_C_virtual_base, "$padding");
            }
          }
        }
        // Record the resulting alignment on the struct when it stems from an
        // explicit specifier, so that an enclosing struct sees it (above)
        // and lays this one out on the boundary GCC uses.
        if(has_explicit_alignment && struct_type.find(ID_C_alignment).is_nil())
        {
          struct_type.set(
            ID_C_alignment,
            from_integer(alignment(struct_type, ns), size_type()));
        }
      }
    }
  }

  // The thunks' `this' adjustments are base-subobject offsets, which include
  // the alignment padding between base subobjects added by the layout above:
  // rebuild their bodies now.  Likewise the virtual-base offsets held in
  // the vtables.
  if(symbol.type.id() == ID_struct)
  {
    finalize_virtual_thunks(symbol);
    do_repeated_subobject_virtual_tables(symbol);
    set_virtual_base_offsets(symbol);
  }

  // Process deferred static member initializers now that all
  // members are declared (N5008 [basic.scope.class]: the initializer is in
  // the scope of the class, so class-local typedefs and other members must
  // resolve; retrying at end-of-class makes them resolvable).
  {
    auto deferred = std::move(deferred_static_initializers);
    deferred_static_initializers.clear();
    for(const auto &[sym_name, class_name] : deferred)
    {
      symbolt &sym = symbol_table.get_writeable_ref(sym_name);
      if(sym.value.is_nil())
        continue;

      const std::size_t errors_before =
        get_message_handler().get_message_count(messaget::M_ERROR);
      try
      {
        sfinae_contextt sfinae_guard{*this};
        // unqualified lookup must see the class's own members
        cpp_save_scopet init_scope_guard(cpp_scopes);
        auto scope_it = cpp_scopes.id_map.find(class_name);
        if(scope_it != cpp_scopes.id_map.end())
          cpp_scopes.go_to(*scope_it->second);
        typecheck_expr(sym.value);
        implicit_typecast(sym.value, sym.type);
        simplify(sym.value, *this);
        get_message_handler().set_message_count(
          messaget::M_ERROR, errors_before);
      }
      catch(...)
      {
        get_message_handler().set_message_count(
          messaget::M_ERROR, errors_before);
        continue;
      }

      // Mark static const integral members as compile-time constants.
      if(
        !sym.is_macro && sym.type.get_bool(ID_C_constant) &&
        (sym.type.id() == ID_signedbv || sym.type.id() == ID_unsignedbv ||
         sym.type.id() == ID_bool || sym.type.id() == ID_c_bool ||
         sym.type.id() == ID_c_enum_tag))
      {
        simplify(sym.value, *this);
        if(sym.value.is_constant())
          sym.is_macro = true;
      }
    }
  }

  // Phase 4 end-of-body resolution sweep:
  // before exiting the class body and tearing down the scope, take
  // one last pass at resolving any lazy components and the typedef
  // symbols Phase 3 may have created for them.  At this point all
  // sibling members are registered, so a forward-reference failure
  // at the original declaration site may now succeed.  For
  // structural failures (libcxx instantiation depth/limits) the
  // retry will still fail under `sfinae_contextt` and the lazy
  // marker remains; that is the correct fallback.
  //
  // We are inside the class scope here, so the helpers' own
  // re-entry guard would defer.  Instead we drive resolution
  // directly via `try_resolve_lazy_member` for components and a
  // mutable retry of `try_resolve_lazy_typedef_symbol` for typedef
  // symbols, both already wrapped in `sfinae_contextt`.  Note: for
  // the symbol path we cannot use the helper (it would defer here);
  // use the type-level helper after temporarily clearing the lazy
  // marker is also unsuitable.  Instead, bypass the re-entry guard
  // by inlining the same retry logic for components only — the
  // typedef symbols share their type with the corresponding
  // component, and updating the component is sufficient for
  // correctness in Phase 4 (the typedef symbol is updated
  // separately at first use outside the class via the
  // `try_resolve_lazy_typedef_symbol` caller in the resolver).
  for(auto &c : to_struct_union_type(symbol.type).components())
  {
    if(!c.get_bool(ID_C_lazy_member_type))
      continue;
    typet candidate = c.type();
    candidate.remove(ID_C_lazy_member_type);
    candidate.remove(ID_lazy_type_source);
    try
    {
      sfinae_contextt sfinae_guard{*this};
      typecheck_type(candidate);
      c.type() = std::move(candidate);
      // Note: the corresponding typedef symbol the producer may
      // have created is not updated here.  Its type still carries
      // the lazy markers and an incrementally different shape
      // (typedef ID_C_typedef self-reference).  Updating it here
      // proved to break downstream consumers (regression on
      // `options.cpp` and `string_container.cpp` in dog-food when
      // attempted: 14/5/98/0 → 12/5/100/0).  The typedef symbol
      // is updated separately at first use outside the class via
      // the `try_resolve_lazy_typedef_symbol` caller in the
      // resolver.
    }
    catch(...)
    {
      // Substitution failure per [temp.deduct.general]/8 — keep the lazy
      // placeholder for subsequent retries at use sites.
    }
  }
}

void cpp_typecheckt::move_member_initializers(
  irept &initializers,
  const code_typet &type,
  exprt &value)
{
  // see if we have initializers
  if(!initializers.get_sub().empty())
  {
    const source_locationt &location = static_cast<const source_locationt &>(
      initializers.find(ID_C_source_location));

    if(type.return_type().id() != ID_constructor)
    {
      error().source_location = location;
      error() << "only constructors are allowed to "
              << "have member initializers" << eom;
      throw 0;
    }

    if(value.is_nil())
    {
      error().source_location = location;
      error() << "only constructors with body are allowed to "
              << "have member initializers" << eom;
      throw 0;
    }

    if(to_code(value).get_statement() != ID_block)
      value = code_blockt{{to_code(value)}};

    exprt::operandst::iterator o_it = value.operands().begin();
    for(const auto &initializer : initializers.get_sub())
    {
      o_it =
        value.operands().insert(o_it, static_cast<const exprt &>(initializer));
      o_it++;
    }
  }
}

void cpp_typecheckt::typecheck_member_function(
  const symbolt &compound_symbol,
  struct_typet::componentt &component,
  irept &initializers,
  const typet &method_qualifier,
  exprt &value)
{
  code_typet &type = to_code_type(component.type());

  if(component.get_bool(ID_is_static))
  {
    if(!method_qualifier.id().empty())
    {
      error().source_location = component.source_location();
      error() << "method is static -- no qualifiers allowed" << eom;
      throw 0;
    }
  }
  else
  {
    // C++23 deducing this: don't add implicit this
    if(!type.get_bool("explicit_this"))
      add_this_to_method_type(compound_symbol, type, method_qualifier);
  }

  if(value.id() == ID_cpp_not_typechecked && value.has_operands())
  {
    move_member_initializers(
      initializers, type, to_multi_ary_expr(value).op0());
  }
  else
    move_member_initializers(initializers, type, value);

  irep_idt f_id = function_identifier(component.type());

  // [temp.type]/1 + [temp.inst]/5: a member function template
  // specialization is a distinct entity for each set of template
  // arguments.  When instantiating one (marker set by
  // instantiate_template), this runs in the function template's
  // instantiation sub-scope, whose `suffix` encodes the template
  // arguments (e.g. "<int>") while its `prefix` is only the enclosing
  // class's prefix.  Include that suffix in the symbol name -- mirroring
  // the class/type naming path -- so that distinct specializations such
  // as TC::f<int> and TC::f<long> get distinct symbols rather than
  // colliding on a single unsuffixed TC::f (unsound when their values
  // differ, e.g. sizeof(U) or std::get<N>).  Two exclusions:
  //   * Constructors/destructors: their template parameters are deduced
  //     from the parameter types, so the signature already distinguishes
  //     specializations.
  // Instances WITHOUT a body are suffixed too: N5008 [temp.type]/1 makes
  // each specialization a distinct entity regardless of whether it is
  // defined, and a declaration-only member template's specializations
  // differ in their RETURN type -- libstdc++'s detection probes
  // (`__result_of_other_impl::_S_test<_Fn, _Args...>`,
  // `__is_invocable_impl::_S_test`, `_Safe_tuple_element_t`'s helpers)
  // are exactly that: `decltype(_S_test<F, A...>(0))` is their only use.
  // Collapsing them onto one unsuffixed symbol handed every later
  // specialization the FIRST one's return type (a void-returning
  // std::bind made every other std::bind in the TU void).
  // A same-signature non-template overload occupying the unsuffixed name
  // (condition 3, e.g. std::_Any_data's `_M_access()` alongside the
  // accessor template `_M_access<T>()`) is handled by instantiate_template:
  // the instance is suffixed here, but if its definition does not survive
  // instantiation, instantiate_template falls back to that non-template
  // overload.  The overload name is recorded below for that fallback.
  const bool is_ctor_or_dtor =
    component.type().id() == ID_code &&
    (to_code_type(component.type()).return_type().id() == ID_constructor ||
     to_code_type(component.type()).return_type().id() == ID_destructor);
  const irep_idt unsuffixed_id = cpp_scopes.current_scope().prefix +
                                 id2string(component.get_base_name()) +
                                 id2string(f_id);
  const bool suffix_instance =
    component.get_bool("#member_fn_template_instance") && !is_ctor_or_dtor;
  // Record the unsuffixed name (signature without the template-argument
  // suffix) so instantiate_template can detect condition 3 -- a same-signature
  // non-template overload occupying that name -- reliably, i.e. after the
  // enclosing class (and thus that overload) has been fully elaborated.  The
  // symbol-table state here, mid-instantiation, is not a reliable indicator.
  if(suffix_instance)
    component.set("#unsuffixed_name", unsuffixed_id);
  const irep_idt instance_suffix =
    suffix_instance ? cpp_scopes.current_scope().suffix : irep_idt();
  irep_idt identifier = cpp_scopes.current_scope().prefix +
                        id2string(component.get_base_name()) +
                        id2string(instance_suffix) + id2string(f_id);

  // N5008 [basic.scope.scope]/4.4: two member declarations with the same
  // parameter-type-list whose trailing requires-clauses are not equivalent
  // declare different functions; both are candidates, and
  // [over.match.viable]/3 and [over.match.best.general]/2.6 choose between them
  // (cpp_typecheck_resolvet::prefer_more_constrained_members).  The symbol
  // name encodes the signature only, so give the later one its own name.
  // A deleted declaration beside a constrained one keeps the historical
  // merge below (libstdc++'s std::pair assignment operators).
  if(component.get(ID_access) == ID_noaccess)
    type.set("#deleted_member", true);
  for(unsigned twin = 1;; ++twin)
  {
    const symbolt *existing = symbol_table.lookup(identifier);
    // the parameter-type-list decides; the return types may differ
    // (`__sentinel<false> end()' beside `__iterator<false> end() requires
    // common_range<_View>')
    if(
      existing == nullptr || existing->type.id() != ID_code ||
      to_code_type(existing->type).parameters() != type.parameters() ||
      existing->type.find("#member_requires") ==
        type.find("#member_requires") ||
      existing->type.get_bool("#deleted_member") ||
      type.get_bool("#deleted_member"))
    {
      break;
    }
    identifier = cpp_scopes.current_scope().prefix +
                 id2string(component.get_base_name()) +
                 id2string(instance_suffix) + id2string(f_id) +
                 "#requires_twin" + std::to_string(twin);
  }

  component.set_name(identifier);
  component.set(ID_prefix, id2string(identifier) + "::");

  if(value.is_not_nil())
    to_code_type(type).set_inlined(true);

  symbolt symbol{identifier, type, compound_symbol.mode};
  symbol.base_name = component.get_base_name();
  symbol.value.swap(value);
  symbol.module = module;
  symbol.location = component.source_location();

  // move early, it must be visible before doing any value
  symbolt *new_symbol;

  const bool symbol_exists = symbol_table.move(symbol, new_symbol);
  if(symbol_exists && new_symbol->is_weak)
  {
    // there might have been an earlier friend declaration
    *new_symbol = std::move(symbol);
  }

  else if(
    symbol_exists && new_symbol->value.is_nil() && symbol.value.is_not_nil() &&
    new_symbol->type == symbol.type && component.get_bool("#constrained"))
  {
    // N5008 [over.match.best.general]/2.6: a constrained member with the same
    // signature as an earlier DELETED one (libstdc++'s C++20 std::pair
    // `operator=(const pair &) = delete;' beside the constrained definition)
    // is the one a well-formed program calls; the deleted declaration made
    // the bodyless symbol, give it the constrained definition.
    new_symbol->value.swap(symbol.value);
    new_symbol->location = symbol.location;
    // ... with the definition's parameter names ([dcl.fct]/3: the deleted
    // declaration left them unnamed)
    new_symbol->type = symbol.type;
  }
  else if(symbol_exists)
  {
    // A template constructor instantiation may produce the same signature
    // as an existing non-template constructor (e.g., template<typename U>
    // allocator(const allocator<U>&) instantiated with U matching T
    // collides with the copy constructor). In that case, keep the existing
    // symbol.
    if(
      new_symbol->type.id() == ID_code &&
      to_code_type(new_symbol->type).return_type().id() == ID_constructor)
    {
      return;
    }

    // A template method may be instantiated multiple times with the same
    // signature when different template arguments produce the same type.
    // Keep the existing symbol.
    if(new_symbol->type == symbol.type)
    {
      return;
    }

    // Different template instantiations of the same method template may
    // produce different return types but identical parameter types (e.g.,
    // template<typename T> static T test(int) instantiated with int and
    // long). The function_identifier only encodes parameter types, so
    // these collide. Keep the existing symbol.
    if(
      new_symbol->type.id() == ID_code && symbol.type.id() == ID_code &&
      to_code_type(new_symbol->type).parameters() ==
        to_code_type(symbol.type).parameters())
    {
      return;
    }

    error().source_location = symbol.location;
    error() << "failed to insert new method symbol: " << symbol.name << '\n'
            << "name of previous symbol: " << new_symbol->name << '\n'
            << "location of previous symbol: " << new_symbol->location << eom;

    throw 0;
  }

  // Is this in a class template?
  // If so, we defer typechecking until used.
  // But for template INSTANTIATIONS (template_class_instance),
  // the methods should be processed — they ARE being used.
  if(
    cpp_scopes.current_scope().get_parent().is_template_scope() &&
    !symbol.type.get_bool(ID_template_class_instance))
  {
    deferred_typechecking.insert(new_symbol->name);
  }
  else
    add_method_body(new_symbol);
}

void cpp_typecheckt::add_this_to_method_type(
  const symbolt &compound_symbol,
  code_typet &type,
  const typet &method_qualifier)
{
  typet subtype;

  if(compound_symbol.type.id() == ID_union)
    subtype = union_tag_typet(compound_symbol.name);
  else
    subtype = struct_tag_typet(compound_symbol.name);

  if(has_const(method_qualifier))
    subtype.set(ID_C_constant, true);

  if(has_volatile(method_qualifier))
    subtype.set(ID_C_volatile, true);

  code_typet::parametert parameter(pointer_type(subtype));
  parameter.set_identifier(ID_this);
  parameter.set_base_name(ID_this);
  parameter.set_this();
  if(!cpp_scopes.current_scope().get_parent().is_template_scope())
    convert_parameter(compound_symbol.mode, parameter);

  code_typet::parameterst &parameters = type.parameters();
  parameters.insert(parameters.begin(), parameter);

  // A constructor or destructor of a class with virtual bases gets a hidden
  // trailing parameter `@most_derived' (defaulted to true): the Itanium C++
  // ABI's complete-object (C1/D1) versus base-object (C2/D2) constructor
  // and destructor distinction (5.1.4), which decides whether the virtual
  // bases are constructed/destroyed by this call ([class.base.init]/13,
  // [class.dtor]/13) and whether the complete object's virtual pointers
  // are installed.  Ordinary construction of a complete object uses the
  // default; a base subobject's constructor is called with `false' by the
  // derived constructor (typecheck_member_initializer) and destructor.
  const irep_idt &ret = type.return_type().id();
  if(
    (ret == ID_constructor || ret == ID_destructor) &&
    compound_symbol.type.id() == ID_struct)
  {
    std::list<irep_idt> vbase_ids;
    get_virtual_bases(to_struct_type(compound_symbol.type), vbase_ids);
    if(!vbase_ids.empty())
    {
      code_typet::parametert most_derived{bool_typet{}};
      most_derived.set_base_name("@most_derived");
      most_derived.default_value() = true_exprt();
      if(!cpp_scopes.current_scope().get_parent().is_template_scope())
        convert_parameter(compound_symbol.mode, most_derived);
      parameters.push_back(most_derived);
    }
  }
}

void cpp_typecheckt::add_anonymous_members_to_scope(
  const symbolt &struct_union_symbol)
{
  const struct_union_typet &struct_union_type =
    to_struct_union_type(struct_union_symbol.type);

  const struct_union_typet::componentst &struct_union_components =
    struct_union_type.components();

  // do scoping -- the members of the struct/union
  // should be visible in the containing struct/union,
  // and that recursively!

  for(const auto &comp : struct_union_components)
  {
    if(comp.type().id() == ID_code)
    {
      // N5008 [class.union.anon]/1 prohibits USER-written member
      // functions; the front end synthesizes special members
      // (constructors, destructor, assignment) for every class,
      // including anonymous unions whose variant members are classes.
      // Those are skipped, not diagnosed.
      const std::string bn = id2string(comp.get_base_name());
      const bool is_special = bn == id2string(struct_union_symbol.base_name) ||
                              (!bn.empty() && bn[0] == '~') ||
                              bn == "operator=";
      if(is_special)
        continue;
      error().source_location = struct_union_symbol.type.source_location();
      error() << "anonymous struct/union member '"
              << struct_union_symbol.base_name
              << "' shall not have function members" << eom;
      throw 0;
    }

    if(comp.get_anonymous())
    {
      const symbolt &symbol = lookup(comp.type().get(ID_identifier));
      // recursive call
      add_anonymous_members_to_scope(symbol);
    }
    else
    {
      const irep_idt &base_name = comp.get_base_name();

      if(cpp_scopes.current_scope().contains(base_name))
      {
        // Re-elaboration of the enclosing template instance re-runs
        // this scoping; re-inserting the SAME member is idempotent,
        // not a redeclaration.
        const auto existing =
          cpp_scopes.current_scope().lookup(base_name, cpp_scopet::SCOPE_ONLY);
        bool same_member = false;
        for(const auto *e : existing)
          if(e->identifier == comp.get_name())
            same_member = true;
        if(same_member)
          continue;
        error().source_location = comp.source_location();
        error() << "'" << base_name << "' already in scope" << eom;
        throw 0;
      }

      cpp_idt &id = cpp_scopes.current_scope().insert(base_name);
      id.id_class = cpp_idt::id_classt::SYMBOL;
      id.identifier = comp.get_name();
      id.class_identifier = struct_union_symbol.name;
      id.is_member = true;
    }
  }
}

void cpp_typecheckt::convert_anon_struct_union_member(
  const cpp_declarationt &declaration,
  const irep_idt &access,
  struct_typet::componentst &components)
{
  // The tag's identifier IS the symbol name; the followed type's
  // ID_name may be absent when the struct was completed through the
  // incomplete->complete swap (the GNU-attributed anonymous member
  // path, where the parser delivers the body separately).
  const irep_idt tag_identifier =
    declaration.type().id() == ID_struct_tag
      ? to_struct_tag_type(declaration.type()).get_identifier()
      : to_union_tag_type(declaration.type()).get_identifier();
  symbolt &struct_union_symbol = symbol_table.get_writeable_ref(tag_identifier);

  if(
    declaration.storage_spec().is_static() ||
    declaration.storage_spec().is_mutable())
  {
    error().source_location = struct_union_symbol.type.source_location();
    error() << "storage class is not allowed here" << eom;
    throw 0;
  }

  // N5008 [class.union.anon]/1: an anonymous union shall not have
  // member functions or static data members; [class.union.general]/4:
  // its non-static data members must not be reference types.  POD-ness
  // is NOT required (a C++03-era leftover): libc++'s
  // __optional_destruct_base holds `union { char __null_state_;
  // value_type __val_; }` where value_type may be an arbitrary class
  // (with bases, non-trivial members, ...).
  for(const auto &c :
      to_struct_union_type(struct_union_symbol.type).components())
  {
    if(c.get_bool(ID_is_type) || c.get_bool(ID_from_base))
      continue;
    if(c.type().id() == ID_code)
    {
      // Special member functions (constructors, the destructor,
      // assignment) are SYNTHESIZED by the front end for every class
      // and are not the user-written member functions
      // [class.union.anon]/1 prohibits.
      const std::string bn = id2string(c.get_base_name());
      const irep_idt compound_base = struct_union_symbol.base_name;
      const bool is_special = bn == id2string(compound_base) ||
                              (!bn.empty() && bn[0] == '~') ||
                              bn == "operator=";
      if(is_special)
        continue;
      error().source_location = struct_union_symbol.type.source_location();
      error() << "anonymous struct/union member with member functions" << eom;
      throw 0;
    }
    if(c.get_bool(ID_is_static))
    {
      error().source_location = struct_union_symbol.type.source_location();
      error() << "anonymous struct/union member with static data members"
              << eom;
      throw 0;
    }
    // [class.union.general]/4 is a rule for UNIONS; an anonymous struct
    // (a GNU/MSVC extension that g++ and clang++ accept) may hold a
    // reference member: libc++ 21's _LIBCPP_COMPRESSED_PAIR is an anonymous
    // struct, and __split_buffer<T, Alloc &> keeps its `allocator_type
    // __alloc_' -- a reference -- in it.
    if(is_reference(c.type()) && struct_union_symbol.type.id() == ID_union)
    {
      error().source_location = struct_union_symbol.type.source_location();
      error() << "anonymous union member of reference type" << eom;
      throw 0;
    }
  }

  // produce an anonymous member
  irep_idt base_name = "#anon_member" + std::to_string(components.size());

  irep_idt identifier = cpp_scopes.current_scope().prefix + base_name.c_str();

  typet compound_type;

  if(struct_union_symbol.type.id() == ID_union)
    compound_type = union_tag_typet(struct_union_symbol.name);
  else
    compound_type = struct_tag_typet(struct_union_symbol.name);

  // the in-place type's own `aligned' and the member's #pragma pack cap
  // travel on the tag type (typecheck_compound_type); the layout reads
  // them from the member's type
  if(declaration.type().find(ID_C_alignment).is_not_nil())
    compound_type.add(ID_C_alignment) = declaration.type().find(ID_C_alignment);
  if(declaration.type().find(ID_C_pragma_pack).is_not_nil())
  {
    compound_type.add(ID_C_pragma_pack) =
      declaration.type().find(ID_C_pragma_pack);
  }

  struct_typet::componentt component(identifier, compound_type);
  component.set_access(access);
  component.set_base_name(base_name);
  component.set_pretty_name(base_name);
  component.set_anonymous(true);
  component.add_source_location() = declaration.source_location();

  components.push_back(component);

  add_anonymous_members_to_scope(struct_union_symbol);

  put_compound_into_scope(component);

  struct_union_symbol.type.set(ID_C_unnamed_object, base_name);
}

/// N5008 [intro.object]/8: a potentially-overlapping subobject of an empty
/// class type ([dcl.attr.nouniqueaddr]/1) may have zero size; in the Itanium
/// C++ ABI (2.4 II.3) it has, and does not take part in the sequential
/// layout.  Such a member keeps its place among the components as a
/// zero-sized array of its class type (so that the class's size and the
/// other members' offsets are those of the ABI), with the class type in
/// the component's `\#nua_type`; place_empty_potentially_overlapping_members
/// gives it its offset and get_component reaches it there.
void cpp_typecheckt::make_empty_potentially_overlapping_members_zero_sized(
  struct_typet &struct_type)
{
  for(auto &c : struct_type.components())
  {
    if(
      !c.get_bool("#no_unique_address") || c.type().id() != ID_struct_tag ||
      c.get_bool(ID_is_static) || c.get_bool(ID_is_type) ||
      c.find("#nua_type").is_not_nil())
    {
      continue;
    }
    const struct_typet &member_class = follow_tag(to_struct_tag_type(c.type()));
    if(member_class.is_incomplete() || !class_is_empty(member_class))
      continue;
    const typet class_type = c.type();
    c.add("#nua_type") = class_type;
    c.type() = array_typet{class_type, from_integer(0, size_type())};
  }
}

/// The offsets of the empty potentially-overlapping members made zero-sized
/// by make_empty_potentially_overlapping_members_zero_sized, as the Itanium
/// C++ ABI (2.4 II.3, "empty data member") and GCC and Clang place them:
/// offset 0, or else the data size of the members declared before it
/// (dsize), rounded up to its alignment, and then further multiples of its
/// alignment -- the first at which no subobject of the same class type lies
/// (N5008 [intro.object]/10: two such objects have distinct addresses).
/// The ABI checks only the subobjects allocated before the member and would
/// move a later member instead; the other members keep their sequential
/// offsets here, so all of them are checked.  The class grows when the
/// member lies beyond its end.
void cpp_typecheckt::place_empty_potentially_overlapping_members(
  struct_typet &struct_type,
  const namespacet &ns)
{
  bool any = false;
  for(const auto &c : struct_type.components())
    any = any || c.find("#nua_type").is_not_nil();
  if(!any)
    return;

  // the class subobjects (tag, offset) of an object of type `type' at
  // `offset': itself, its empty bases, and those of its members
  using subobjectst = std::vector<std::pair<irep_idt, bytest>>;
  std::function<void(const typet &, const bytest &, subobjectst &)> collect =
    [&](const typet &type, const bytest &offset, subobjectst &out)
  {
    if(type.id() == ID_array)
    {
      const auto &array = to_array_type(type);
      const typet *element = &array.element_type();
      while(element->id() == ID_array)
        element = &to_array_type(*element).element_type();
      // only class elements have class subobjects
      if(element->id() != ID_struct_tag)
        return;
      const auto n = numeric_cast<mp_integer>(array.size());
      const auto element_size = pointer_offset_size(array.element_type(), ns);
      // (an array of more than 2^16 class objects is not searched)
      if(!n.has_value() || !element_size.has_value() || *n > 65536)
        return;
      for(mp_integer i = 0; i < *n; ++i)
        collect(array.element_type(), offset + i * *element_size, out);
      return;
    }
    if(type.id() != ID_struct_tag)
      return;
    out.emplace_back(to_struct_tag_type(type).get_identifier(), offset);
    const struct_typet &st = follow_tag(to_struct_tag_type(type));
    if(st.is_incomplete())
      return;
    for(const auto &b : st.bases())
      if(class_is_empty(follow_tag(b.type())))
        collect(b.type(), offset, out);
    for(const auto &c : st.components())
    {
      if(
        c.type().id() == ID_code || c.get_bool(ID_is_static) ||
        c.get_bool(ID_is_type) || c.get_is_padding())
      {
        continue;
      }
      if(c.find("#nua_type").is_not_nil())
      {
        collect(
          static_cast<const typet &>(c.find("#nua_type")),
          offset + bytest{numeric_cast_v<mp_integer>(to_constant_expr(
                     static_cast<const exprt &>(c.find("#nua_offset"))))},
          out);
        continue;
      }
      const auto member_offset_bytes = member_offset(st, c.get_name(), ns);
      if(member_offset_bytes.has_value())
        collect(c.type(), offset + *member_offset_bytes, out);
    }
  };

  subobjectst placed;
  for(const auto &b : struct_type.bases())
    if(class_is_empty(follow_tag(b.type())))
      collect(b.type(), bytest{0}, placed);
  for(const auto &c : struct_type.components())
  {
    if(
      c.type().id() == ID_code || c.get_bool(ID_is_static) ||
      c.get_bool(ID_is_type) || c.get_is_padding() ||
      c.find("#nua_type").is_not_nil())
    {
      continue;
    }
    const auto member_offset_bytes =
      member_offset(struct_type, c.get_name(), ns);
    if(member_offset_bytes.has_value())
      collect(c.type(), *member_offset_bytes, placed);
  }

  bytest end{0};
  // a member inherited from a base keeps its place in the base subobject:
  // its offset is relative to the base it was copied from
  // (add_base_components), which lies at its offset in this class (0 for
  // an empty base)
  for(auto &c : struct_type.components())
  {
    if(c.find("#nua_type").is_nil() || !c.get_bool(ID_from_base))
      continue;
    const auto &path = c.find(ID_C_subobject_path).get_sub();
    bytest base_offset{0};
    if(!path.empty())
    {
      for(const auto &subobject : base_subobjects(struct_type, path[0].id()))
      {
        if(subobject.path.size() == 1)
          base_offset = subobject.offset;
      }
    }
    const bytest offset =
      base_offset + bytest{numeric_cast_v<mp_integer>(to_constant_expr(
                      static_cast<const exprt &>(c.find("#nua_offset"))))};
    c.add("#nua_offset") = from_integer(offset, size_type());
    const typet &class_type = static_cast<const typet &>(c.find("#nua_type"));
    collect(class_type, offset, placed);
    end = std::max(end, offset + pointer_offset_size(class_type, ns).value());
  }
  bytest data_size{0};
  for(auto &c : struct_type.components())
  {
    if(
      c.type().id() == ID_code || c.get_bool(ID_is_static) ||
      c.get_bool(ID_is_type) || c.get_is_padding() ||
      (c.find("#nua_type").is_not_nil() && c.get_bool(ID_from_base)))
    {
      continue;
    }
    if(c.find("#nua_type").is_nil())
    {
      const auto member_offset_bytes =
        member_offset(struct_type, c.get_name(), ns);
      const auto member_size = pointer_offset_size(c.type(), ns);
      if(member_offset_bytes.has_value() && member_size.has_value())
        data_size = std::max(data_size, *member_offset_bytes + *member_size);
      continue;
    }
    const typet &class_type = static_cast<const typet &>(c.find("#nua_type"));
    const bytest step = alignment(class_type, ns);
    bytest offset{0};
    for(bool first = true;; first = false)
    {
      if(!first)
      {
        // after offset 0: dsize rounded up to the alignment, then onwards
        const bytest start = ((data_size + step - bytest{1}) / step) * step;
        offset = offset < start ? start : offset + step;
      }
      subobjectst candidate;
      collect(class_type, offset, candidate);
      bool conflict = false;
      for(const auto &s : candidate)
        for(const auto &p : placed)
          conflict = conflict || s == p;
      if(!conflict)
      {
        placed.insert(placed.end(), candidate.begin(), candidate.end());
        break;
      }
    }
    c.add("#nua_offset") = from_integer(offset, size_type());
    end = std::max(end, offset + pointer_offset_size(class_type, ns).value());
  }

  const auto size = pointer_offset_size(struct_type, ns);
  if(size.has_value() && end > *size)
  {
    const bytest a = alignment(struct_type, ns);
    const bytest grown = ((end + a - bytest{1}) / a) * a;
    struct_typet::componentt tail{
      "$nua_tail",
      unsignedbv_typet{numeric_cast_v<std::size_t>(
        (grown - *size) * config.ansi_c.char_width)}};
    tail.set_is_padding(true);
    struct_type.components().push_back(std::move(tail));
  }
}

/// The lvalue of the empty potentially-overlapping member \p component (see
/// make_empty_potentially_overlapping_members_zero_sized) of \p object, of
/// its class type, at its offset: `*(T *)((char *)&object + offset)`.  An
/// empty class has no state, so of an rvalue object (a prvalue, which has
/// no address) the member's value is that of any object of the class,
/// after the object's evaluation: `(object, T{})`.
static exprt potentially_overlapping_member(
  const exprt &object,
  const struct_typet::componentt &component,
  bool constant,
  const source_locationt &source_location,
  const namespacet &ns)
{
  typet class_type = static_cast<const typet &>(component.find("#nua_type"));
  if(constant)
    class_type.set(ID_C_constant, true);
  const bool addressable = object.get_bool(ID_C_lvalue) ||
                           object.id() == ID_dereference ||
                           object.id() == ID_symbol ||
                           object.id() == ID_member || object.id() == ID_index;
  if(!addressable)
  {
    auto value = zero_initializer(class_type, source_location, ns);
    CHECK_RETURN(value.has_value());
    exprt evaluated{ID_comma, class_type};
    evaluated.add_to_operands(
      typecast_exprt{object, empty_typet{}}, std::move(*value));
    evaluated.add_source_location() = source_location;
    evaluated.set("#potentially_overlapping_member", true);
    static_cast<irept &>(evaluated).add("#declared_type") =
      component.find("#nua_type");
    return evaluated;
  }
  const exprt bytes = typecast_exprt{
    address_of_exprt{object}, pointer_type(unsigned_char_type())};
  const exprt at = plus_exprt{
    bytes,
    typecast_exprt{
      static_cast<const exprt &>(component.find("#nua_offset")),
      signed_size_type()}};
  dereference_exprt member{
    typecast_exprt{at, pointer_type(class_type)}, class_type};
  member.set(ID_C_lvalue, true);
  member.set("#potentially_overlapping_member", true);
  static_cast<irept &>(member).add("#declared_type") =
    component.find("#nua_type");
  member.add_source_location() = source_location;
  return std::move(member);
}

/// N5008 [expr.ref]/7.2: a non-mutable member of a const object is const;
/// for an array member that is its element type ([basic.type.qualifier]/3:
/// cv-qualifiers applied to an array type attach to its elements), so that
/// `const T (&)[N]' and the deduction of `T (&)[N]' see it -- `std::span{
/// p.data}' with `const P p' deduced span<T> rather than span<const T>
static void make_const_member_type(typet &type)
{
  typet *element = &type;
  while(element->id() == ID_array)
    element = &to_array_type(*element).element_type();
  element->set(ID_C_constant, true);
}

bool cpp_typecheckt::get_component(
  const source_locationt &source_location,
  const exprt &object,
  const irep_idt &component_name,
  exprt &member)
{
  PRECONDITION(
    object.type().id() == ID_struct_tag || object.type().id() == ID_union_tag);

  struct_union_typet final_type =
    object.type().id() == ID_struct_tag
      ? static_cast<const struct_union_typet &>(
          follow_tag(to_struct_tag_type(object.type())))
      : static_cast<const struct_union_typet &>(
          follow_tag(to_union_tag_type(object.type())));

  const struct_union_typet::componentst &components = final_type.components();

  for(const auto &component : components)
  {
    member_exprt tmp(object, component.get_name(), component.type());
    tmp.add_source_location() = source_location;

    if(component.get_name() == component_name)
    {
      // A member of a VIRTUAL base reached through a pointer or reference
      // (the object is a dereference): its position depends on the most
      // derived object, so go through the pointer conversion to the virtual
      // base, which reads the offset from the vtable (Itanium C++ ABI
      // 2.5.2).  A complete object (a named variable) uses its own layout.
      // A constructor or destructor of the complete object (its virtual
      // pointer installs, marked `#complete_object') uses the class's own
      // layout: a static offset, independent of the vtable in place.
      const irep_idt virtual_base = component.get(ID_C_virtual_base);
      if(
        !virtual_base.empty() && virtual_base != "$padding" &&
        object.id() == ID_dereference && object.type().id() == ID_struct_tag &&
        symbol_table.has_symbol(virtual_base))
      {
        exprt pointer = to_dereference_expr(object).pointer();
        if(pointer.type().id() == ID_pointer)
        {
          struct_tag_typet vbase_tag(virtual_base);
          if(object.type().get_bool(ID_C_constant))
            vbase_tag.set(ID_C_constant, true);
          make_ptr_typecast(
            pointer,
            pointer_type(vbase_tag),
            /*static_virtual_base_offset=*/object.get_bool("#complete_object"));
          dereference_exprt vbase_object(pointer);
          vbase_object.type() = vbase_tag;
          vbase_object.set(ID_C_lvalue, object.get_bool(ID_C_lvalue));
          vbase_object.add_source_location() = source_location;
          tmp =
            member_exprt(vbase_object, component.get_name(), component.type());
          tmp.add_source_location() = source_location;
        }
      }

      member.swap(tmp);

      bool not_ok = check_component_access(component, final_type);
      if(not_ok)
      {
        if(disable_access_control)
        {
          member.set(ID_C_not_accessible, true);
          member.set(ID_C_access, component.get(ID_access));
        }
        else
        {
          error().source_location = source_location;
          error() << "member '" << component_name << "' is not accessible ("
                  << component.get(ID_access) << ")" << eom;
          throw 0;
        }
      }

      if(object.get_bool(ID_C_lvalue))
        member.set(ID_C_lvalue, true);

      const bool const_member = object.type().get_bool(ID_C_constant) &&
                                !component.get_bool(ID_is_mutable);
      if(const_member)
        make_const_member_type(member.type());

      member.add_source_location() = source_location;

      if(component.find("#nua_type").is_not_nil())
      {
        member = potentially_overlapping_member(
          object,
          component,
          const_member || member.type().get_bool(ID_C_constant),
          source_location,
          *this);
      }

      return true; // component found
    }
    else if(
      (component.type().id() == ID_struct_tag &&
       follow_tag(to_struct_tag_type(component.type()))
         .find(ID_C_unnamed_object)
         .is_not_nil()) ||
      (component.type().id() == ID_union_tag &&
       follow_tag(to_union_tag_type(component.type()))
         .find(ID_C_unnamed_object)
         .is_not_nil()) ||
      component.type().find(ID_C_unnamed_object).is_not_nil())
    {
      // could be anonymous union or struct

      if(
        component.type().id() == ID_union_tag ||
        component.type().id() == ID_struct_tag)
      {
        // N5008 [class.union.anon]/1, [expr.ref]/7.2: the anonymous member
        // subobject is an lvalue when the object is, so a member reached
        // through it stays an lvalue when the expression is type-checked
        // again (an array in an anonymous union indexed on the left of an
        // assignment, libstdc++ 16's `_M_local_buf[__len++] = *__beg' in
        // basic_string::_M_construct -- "not an lvalue").
        if(object.get_bool(ID_C_lvalue))
          tmp.set(ID_C_lvalue, true);
        // recursive call!
        if(get_component(source_location, tmp, component_name, member))
        {
          if(check_component_access(component, final_type))
          {
            error().source_location = source_location;
            error() << "member '" << component_name << "' is not accessible"
                    << eom;
            throw 0;
          }

          if(object.get_bool(ID_C_lvalue))
            member.set(ID_C_lvalue, true);

          if(
            object.get_bool(ID_C_constant) &&
            !component.get_bool(ID_is_mutable))
          {
            make_const_member_type(member.type());
          }

          member.add_source_location() = source_location;
          return true; // component found
        }
      }
    }
  }

  return false; // component not found
}

bool cpp_typecheckt::check_component_access(
  const struct_union_typet::componentt &component,
  const struct_union_typet &struct_union_type)
{
  const irep_idt &access = component.get(ID_access);

  if(access == ID_public)
    return false; // ok

  const irep_idt &struct_identifier = struct_union_type.get(ID_name);

  // N5008 [class.access.general]/1 + [class.default.ctor]/4: the body of an
  // implicitly-defined constructor/destructor is a member of its class, so
  // the member initializations it performs may name that class's OWN
  // members whatever their access.  Exact match only: a base class's
  // private members remain inaccessible there
  // (regression/cpp/Protection1 -- `class B : A {}` with A's private
  // default constructor must still be rejected).
  if(
    !implicit_definition_class.empty() &&
    struct_identifier == implicit_definition_class &&
    !component.get_bool(ID_from_base))
  {
    return false; // accessible
  }

  // A member inherited from a base class is, in addition to being
  // accessible as named in the type of the object through which it is
  // used ([class.access.base]/5.2-5.3, handled via struct_identifier
  // below), accessible from the class that *declares* it and -- for a
  // protected member -- from classes derived from that declaring class
  // ([class.access.base]/5.4): a member or friend of the declaring base
  // may name the member on an object of any derived type, even when the
  // member is inaccessible (noaccess) as named through that derived
  // type.  Resolve the declaring class (the unique base carrying the
  // member without ID_from_base) and the member's access there, so both
  // can be consulted alongside the object's type.
  const struct_typet *declaring_type = nullptr;
  irep_idt declaring_access;
  if(component.get_bool(ID_from_base) && struct_union_type.id() == ID_struct)
  {
    const irep_idt &component_name = component.get_name();
    std::set<irep_idt> bases;
    get_bases(to_struct_type(struct_union_type), bases);
    for(const auto &base_name : bases)
    {
      const symbolt &base_symbol = lookup(base_name);
      if(base_symbol.type.id() != ID_struct)
        continue;
      const struct_typet &base_struct = to_struct_type(base_symbol.type);
      for(const auto &c : base_struct.components())
      {
        if(c.get_name() == component_name && !c.get_bool(ID_from_base))
        {
          declaring_type = &base_struct;
          declaring_access = c.get(ID_access);
          break;
        }
      }
      if(declaring_type != nullptr)
        break;
    }
  }

  // A non-inherited inaccessible member is genuinely inaccessible; an
  // inherited one may still be reachable from its declaring class, so
  // only bail out early when there is no declaring class to consult.
  if(access == ID_noaccess && declaring_type == nullptr)
    return true; // not ok

  for(cpp_scopet *pscope = &(cpp_scopes.current_scope());
      !(pscope->is_root_scope());
      pscope = &(pscope->get_parent()))
  {
    if(pscope->is_class())
    {
      // The declaring class may always name its own member, whatever
      // its access as seen through the object's (derived) type.
      if(
        declaring_type != nullptr &&
        pscope->identifier == declaring_type->get(ID_name))
        return false; // ok

      // Accessible as named through the object's own type (unless the
      // member is inaccessible there).
      if(access != ID_noaccess && pscope->identifier == struct_identifier)
        return false; // ok

      // The enclosing class may still be mid-elaboration (e.g. while
      // instantiating its constructor); without a complete struct
      // definition the derived-from relationships below cannot be
      // evaluated, so move on to the enclosing scope.
      const symbolt &scope_symbol = lookup(pscope->identifier);
      if(
        scope_symbol.type.id() != ID_struct ||
        to_struct_type(scope_symbol.type).is_incomplete())
        continue;

      const struct_typet &scope_struct = to_struct_type(scope_symbol.type);

      // N5008 [class.union.general]/4: a union has no base classes and is
      // not a base class, so nothing derives from a union (libc++
      // variant's `__union' storage accessed from `__variant_detail::
      // __access::__union::__get_alt').
      const bool derived_from_object =
        struct_union_type.id() == ID_struct &&
        subtype_typecast(scope_struct, to_struct_type(struct_union_type));
      const bool derived_from_declaring =
        declaring_type != nullptr &&
        subtype_typecast(scope_struct, *declaring_type);

      // Protected members are accessible from classes derived from the
      // class through which they are named, resp. that declares them.
      if(
        (access == ID_protected && derived_from_object) ||
        (declaring_access == ID_protected && derived_from_declaring))
        return false; // ok

      // Compiler-generated members (e.g. vtable pointers) whose names
      // contain '@' are always accessible from derived classes.
      if(
        (derived_from_object || derived_from_declaring) &&
        id2string(component.get_name()).find('@') != std::string::npos)
        return false; // ok

      // Private members are not accessible from derived classes, but
      // N5008 [class.access.nest]/1: a nested class is a member and has
      // the same access rights as any other member, so move on to the
      // enclosing scope.  This is CWG 45, a defect report against C++98;
      // GCC and Clang apply it in every language mode.
      continue;
    }
  }

  // check friendship
  const auto befriended_here = [this](const irept &granting_type)
  {
    const irept::subt &friends = granting_type.find(ID_C_friends).get_sub();

    for(const auto &friend_symb : friends)
    {
      const cpp_scopet &friend_scope =
        cpp_scopes.get_scope(friend_symb.get(ID_identifier));

      for(cpp_scopet *pscope = &(cpp_scopes.current_scope());
          !(pscope->is_root_scope());
          pscope = &(pscope->get_parent()))
      {
        if(friend_scope.identifier == pscope->identifier)
          return true; // ok

        // N5008 [temp.friend]/1: a friend FUNCTION TEMPLATE's
        // specializations are friends, too.  The converting body's
        // function scope names the SPECIALIZATION; its symbol links back
        // to the template through ID_C_template (set by
        // instantiate_template).  Compare that link against the recorded
        // friend template.
        {
          const symbolt *fn_sym = symbol_table.lookup(pscope->identifier);
          if(
            fn_sym != nullptr && fn_sym->type.id() == ID_code &&
            fn_sym->type.get(ID_C_template) == friend_symb.get(ID_identifier) &&
            !fn_sym->type.get(ID_C_template).empty())
          {
            return true; // ok: specialization of a friend template
          }
        }

        // Check if this scope is an instantiation of the friend template.
        if(pscope->is_class())
        {
          // For template friend declarations, the friend scope points to
          // the template class (e.g., "tag-B"), while the current scope
          // is an instantiation (e.g., "tag-B<int>"). Check if the scope
          // identifier starts with the friend identifier followed by '<'.
          const std::string &friend_id = id2string(friend_scope.identifier);
          const std::string &scope_id = id2string(pscope->identifier);
          if(
            scope_id.size() > friend_id.size() &&
            scope_id.compare(0, friend_id.size(), friend_id) == 0 &&
            scope_id[friend_id.size()] == '<')
          {
            return true; // ok — instantiation of friend template
          }

          // N5008 [class.friend]/2: the friend's member declarations may name
          // the granting class's private members, and by
          // [class.access.nest]/1 (CWG 45, applied in every language mode)
          // that includes the members of a class nested in the friend.
          continue;
        }
      }
    }
    return false;
  };
  if(befriended_here(struct_union_type))
    return false; // ok
  // N5008 [class.access.base]/5.4: a member of a base class B of the naming
  // class N is accessible if B is accessible and the member is accessible
  // as named in B -- for a friend of B, also B's protected and private
  // members (a friend of __ctor naming `__impl().__as_base()', libc++'s
  // variant)
  if(
    declaring_type != nullptr && struct_union_type.id() == ID_struct &&
    base_publicly_accessible(
      to_struct_type(struct_union_type), *declaring_type) &&
    befriended_here(*declaring_type))
  {
    return false; // ok
  }

  // N5008 [class.access.base]/5.4, applied at every level: m named in N is
  // accessible at R if a base class B of N is accessible at R ([class.access
  // .base]/4) and m is accessible at R when named in B, by /5.1-5.3 or
  // again by /5.4.  The case above covers B = the declaring class; an
  // intermediate base may grant it too: `struct D : private A { friend
  // struct B; }; struct E : D {};' -- in B, e.m names A::m in E, where it is
  // inaccessible, but D is a public base of E and m is a private member of D,
  // accessible to D's friend B.
  if(struct_union_type.id() == ID_struct)
  {
    const irep_idt &component_name = component.get_name();
    // R occurs in a direct member or friend of class X ([class.access.nest]/1:
    // a nested class's members count as members)
    const auto in_member_or_friend = [&](const struct_typet &x)
    {
      for(cpp_scopet *pscope = &(cpp_scopes.current_scope());
          !(pscope->is_root_scope());
          pscope = &(pscope->get_parent()))
      {
        if(pscope->is_class() && pscope->identifier == x.get(ID_name))
          return true;
      }
      return befriended_here(x);
    };
    std::function<bool(const struct_typet &, std::size_t)> named_accessible =
      [&](const struct_typet &x, std::size_t depth) -> bool
    {
      if(depth > 32)
        return false;
      const irep_idt *access_in_x = nullptr;
      for(const auto &c : x.components())
      {
        if(c.get_name() == component_name)
        {
          access_in_x = &c.get(ID_access);
          break;
        }
      }
      if(access_in_x == nullptr)
        return false;
      // [class.access.base]/5.1-5.3 (the derived-class case of /5.3 is
      // handled above, for the naming class's hierarchy)
      if(*access_in_x == ID_public)
        return true;
      if(
        (*access_in_x == ID_private || *access_in_x == ID_protected) &&
        in_member_or_friend(x))
      {
        return true;
      }
      // /5.4: through a direct base B of X that is accessible at R -- a
      // public base (/4.1), or any base when R is in a member or friend of
      // X (/4.2); the recursion covers /4.4's chains
      for(const auto &b : x.bases())
      {
        if(static_cast<const exprt &>(b).type().id() != ID_struct_tag)
          continue;
        const symbolt &base_symbol = lookup(b.type());
        if(base_symbol.type.id() != ID_struct)
          continue;
        const irep_idt &base_access = b.get(ID_access);
        if(base_access != ID_public && !in_member_or_friend(x))
          continue;
        if(named_accessible(to_struct_type(base_symbol.type), depth + 1))
          return true;
      }
      return false;
    };
    for(const auto &b : to_struct_type(struct_union_type).bases())
    {
      if(static_cast<const exprt &>(b).type().id() != ID_struct_tag)
        continue;
      const symbolt &base_symbol = lookup(b.type());
      if(base_symbol.type.id() != ID_struct)
        continue;
      if(
        b.get(ID_access) != ID_public &&
        !in_member_or_friend(to_struct_type(struct_union_type)))
      {
        continue;
      }
      if(named_accessible(to_struct_type(base_symbol.type), 0))
        return false; // ok
    }
  }

  return true; // not ok
}

void cpp_typecheckt::get_bases(
  const struct_typet &type,
  std::set<irep_idt> &set_bases) const
{
  for(const auto &b : type.bases())
  {
    DATA_INVARIANT(b.id() == ID_base, "base class expression expected");

    if(static_cast<const exprt &>(b).type().id() != ID_struct_tag)
      continue;
    const symbolt &base_sym = lookup(b.type());
    if(base_sym.type.id() != ID_struct)
      continue;
    const struct_typet &base = to_struct_type(base_sym.type);

    set_bases.insert(base.get(ID_name));
    get_bases(base, set_bases);
  }
}

void cpp_typecheckt::get_virtual_bases(
  const struct_typet &type,
  std::list<irep_idt> &vbases) const
{
  // Inheritance graph order (Itanium C++ ABI 2.4 II.3, depth-first and
  // left-to-right), each virtual base once at its first occurrence; the
  // virtual bases of a virtual base follow it.
  for(const auto &b : type.bases())
  {
    DATA_INVARIANT(b.id() == ID_base, "base class expression expected");

    if(static_cast<const exprt &>(b).type().id() != ID_struct_tag)
      continue;
    const symbolt &base_sym = lookup(b.type());
    if(base_sym.type.id() != ID_struct)
      continue;
    const struct_typet &base = to_struct_type(base_sym.type);

    if(
      b.get_bool(ID_virtual) &&
      std::find(vbases.begin(), vbases.end(), base.get(ID_name)) ==
        vbases.end())
    {
      vbases.push_back(base.get(ID_name));
    }

    get_virtual_bases(base, vbases);
  }
}

bool cpp_typecheckt::subtype_typecast(
  const struct_typet &from,
  const struct_typet &to) const
{
  // N5008 [conv.ptr]/3, [class.derived.general]/2: an incomplete class has
  // no (known) bases; two incomplete classes carry no name to compare, and
  // `struct A; struct B;' were taken for the same class
  if(from.get(ID_name).empty() || to.get(ID_name).empty())
    return false;
  if(from.get(ID_name) == to.get(ID_name))
    return true;

  std::set<irep_idt> bases;

  get_bases(from, bases);

  return bases.find(to.get(ID_name)) != bases.end();
}

/// N5008 [basic.scope.param]/1, [dcl.fct]/1: a parameter's scope extends
/// to the end of its declarator, so a trailing-return-type names the
/// parameters (`static auto _Call(_Callable _Obj) -> decltype(_Obj)`, the
/// MSVC STL's _Invoker1).  The parser moved a member's trailing return type
/// into \p declaration's type, which the class body type-checks before the
/// member's parameters exist; type-check it with them bound as local
/// symbols of a block scope, usable in unevaluated operands.  On failure the
/// type is left for the ordinary member path.
void cpp_typecheckt::typecheck_member_trailing_return_type(
  cpp_declarationt &declaration)
{
  if(declaration.declarators().size() != 1)
    return;
  const typet &function_type = declaration.declarators().front().type();
  if(function_type.id() != ID_function_type)
    return;
  const typet saved_type = declaration.type();
  const std::size_t errors_before =
    get_message_handler().get_message_count(messaget::M_ERROR);
  cpp_save_scopet saved_scope{cpp_scopes};
  cpp_scopes.new_block_scope();
  try
  {
    for(const auto &p : function_type.find(ID_parameters).get_sub())
    {
      if(p.id() != ID_cpp_declaration)
        continue;
      const cpp_declarationt &parameter = to_cpp_declaration(p);
      if(parameter.declarators().empty())
        continue;
      const cpp_declaratort &d = parameter.declarators().front();
      const irep_idt name = d.name().get_base_name();
      if(name.empty())
        continue;
      typet type = d.merge_type(parameter.type());
      typecheck_type(type);
      bind_requires_parameter(name, type);
    }
    typecheck_type(declaration.type());
  }
  catch(...)
  {
    get_message_handler().set_message_count(messaget::M_ERROR, errors_before);
    declaration.type() = saved_type;
  }
}

/// N5008 [class.dtor]/4: at the end of the definition of a class, overload
/// resolution among the prospective destructors with an empty argument list
/// selects the destructor.  Candidates whose trailing requires-clause is not
/// satisfied are not viable ([over.match.viable]/3); of several viable ones
/// a constrained one is preferred over an unconstrained one
/// ([over.match.best.general]/2.6).  The selected destructor becomes the first
/// destructor component; the definitions of the others are not instantiated
/// ([temp.inst]/4) -- `~X() requires(!trivial) { destroy(); }` of a
/// trivially destructible specialization calls a member whose own
/// constraint fails (libc++'s std::expected::__repr).
void cpp_typecheckt::select_prospective_destructor(
  struct_union_typet::componentst &components)
{
  const auto is_prospective_destructor =
    [](const struct_union_typet::componentt &c)
  {
    return !c.get_bool(ID_from_base) && c.type().id() == ID_code &&
           to_code_type(c.type()).return_type().id() == ID_destructor &&
           c.type().get("#thunk_target").empty();
  };
  std::vector<std::size_t> prospective;
  for(std::size_t i = 0; i < components.size(); ++i)
    if(is_prospective_destructor(components[i]))
      prospective.push_back(i);
  if(prospective.size() < 2)
    return;

  std::size_t selected = prospective.front();
  bool selected_viable = false;
  bool selected_constrained = false;
  for(const std::size_t i : prospective)
  {
    const auto &c = components[i];
    const bool constrained = c.type().find("#member_requires").is_not_nil();
    if(!member_constraints_satisfied(symbol_exprt{c.get_name(), c.type()}))
      continue;
    if(!selected_viable || (constrained && !selected_constrained))
    {
      selected = i;
      selected_viable = true;
      selected_constrained = constrained;
    }
  }
  if(!selected_viable)
    return;

  // the destructor calls (cpp_destructor, and get_destructor in goto
  // conversion) take the first destructor component
  std::swap(components[prospective.front()], components[selected]);
  std::set<irep_idt> removed;
  for(const std::size_t i : prospective)
  {
    if(i != prospective.front())
      removed.insert(components[i].get_name());
  }
  for(auto it = method_bodies.begin(); it != method_bodies.end();)
  {
    if(removed.count(it->method_symbol->name) != 0)
      it = method_bodies.erase(it);
    else
      ++it;
  }
  for(const auto &name : removed)
  {
    deferred_method_bodies.erase(name);
    if(symbolt *symbol = symbol_table.get_writeable(name))
      symbol->value.make_nil();
  }
}

/// N5008 [over.match.viable]/3, [temp.inst]/17, [temp.constr.decl]/3: the
/// associated constraints of a non-template member of a class template
/// specialization are its trailing requires-clause (recorded as
/// \#member_requires by typecheck_compound_declarator), checked with the
/// parameter mapping of the class: its template parameters bound to the
/// specialization's arguments, in the class's scope.  The result depends
/// on the member alone and is cached.  An `it(it<!Const> i) requires Const`
/// converting constructor of iterator<false> is thus not viable for a copy
/// of an iterator<false> -- considering it recursed through iterator<true>'s
/// constructor without bound.
bool cpp_typecheckt::member_constraints_satisfied(const exprt &candidate)
{
  const irept &requires_clause = candidate.type().find("#member_requires");
  if(requires_clause.is_nil() || requires_clause.id() == ID_nil)
    return true;
  const irep_idt &name = candidate.id() == ID_member
                           ? candidate.get(ID_component_name)
                           : candidate.get(ID_identifier);
  if(!name.empty())
  {
    const auto cached = member_constraint_cache.find(name);
    if(cached != member_constraint_cache.end())
      return cached->second;
  }
  const irep_idt &class_id = candidate.type().get(ID_C_member_name);
  const symbolt *class_symbol = symbol_table.lookup(class_id);
  const auto scope_it = cpp_scopes.id_map.find(class_id);
  if(class_symbol == nullptr || scope_it == cpp_scopes.id_map.end())
    return true;
  bool satisfied = true;
  {
    cpp_saved_template_mapt saved_map{template_map};
    cpp_save_scopet saved_scope{cpp_scopes};
    bind_class_instance_parameters(*class_symbol, template_map);
    cpp_scopes.go_to(*scope_it->second);
    // [temp.constr.decl]/3, [temp.constr.atomic]/1: for a specialization of
    // a member function TEMPLATE the parameter mapping also binds the
    // template's own parameters (`template <class O> int m(O) requires
    // requires { sizeof(O); }'), which are looked up in the template's
    // parameter scope
    const irept &fn_template = candidate.type().find("#fn_template_type");
    const irept &fn_args = candidate.type().find("#fn_template_args");
    if(fn_template.is_not_nil() && fn_args.is_not_nil())
    {
      const template_typet &template_type =
        static_cast<const template_typet &>(fn_template);
      template_map.build(
        template_type, static_cast<const cpp_template_args_tct &>(fn_args));
      if(!template_type.template_parameters().empty())
      {
        const auto &first = template_type.template_parameters().front();
        const std::string pid = id2string(
          first.id() == ID_type ? first.type().get(ID_identifier)
                                : first.get(ID_identifier));
        const auto sep = pid.rfind("::");
        const auto template_scope =
          sep == std::string::npos ? cpp_scopes.id_map.end()
                                   : cpp_scopes.id_map.find(pid.substr(0, sep));
        if(template_scope != cpp_scopes.id_map.end())
          cpp_scopes.go_to(*template_scope->second);
      }
    }
    // [basic.scope.param]/1: the clause is in the scope of the parameters
    if(candidate.type().id() == ID_code)
    {
      for(const auto &parameter : to_code_type(candidate.type()).parameters())
      {
        if(!parameter.get_this() && !parameter.get_base_name().empty())
          bind_requires_parameter(parameter.get_base_name(), parameter.type());
      }
    }
    const auto value =
      evaluate_constraint(static_cast<const exprt &>(requires_clause));
    satisfied = !value.has_value() || *value;
  }
  if(!name.empty())
    member_constraint_cache[name] = satisfied;
  return satisfied;
}

bool cpp_typecheckt::base_publicly_accessible(
  const struct_typet &from,
  const struct_typet &to) const
{
  if(from.get(ID_name) == to.get(ID_name))
    return true;

  if(disable_access_control)
    return true;

  // Check if we're inside the derived class or any of its bases — if so,
  // all bases are accessible regardless of access specifier
  // (N5008 [class.access.base]/4-5: a base is accessible where a
  // hypothetical public member of it would be, and members of the
  // derived class may use their own protected/private bases).  Walk
  // BOTH the current scope chain and the recorded point of use: during
  // overload resolution the current scope is moved into the candidate's
  // class, so the calling member's context — e.g. the mem-initializer
  // `dereference(..., *this, ...)` of goto_program_dereferencet, whose
  // base dereference_callbackt is PROTECTED — is only visible through
  // access_judgment_scope (the same dual walk the friend rule below
  // uses).
  const irep_idt &from_name = from.get(ID_name);

  // N5008 [class.access.general]/1: inside the body of an
  // implicitly-defined constructor/destructor of this very class, its own
  // members are accessible.  Exact match only -- a base's private
  // members stay inaccessible (regression/cpp/Protection1).

  {
    cpp_scopet *chains[2] = {
      cpp_scopes.current_scope_ptr, access_judgment_scope};
    for(cpp_scopet *chain_start : chains)
    {
      if(chain_start == nullptr)
        continue;
      for(cpp_scopet *scope = chain_start; !scope->is_root_scope();
          scope = &scope->get_parent())
      {
        if(scope->is_class())
        {
          if(scope->identifier == from_name)
            return true;
          // A member of a class derived from N is handled by
          // [class.access.base]/4.3 below; a member of a base of N (B
          // itself) gets no access to a private base of N.
        }
      }
    }
  }

  // N5008 [class.access.base]/4-5: a base class B of N is accessible at R
  // if (among others) R occurs in a member or FRIEND of class N -- the
  // access of the base-specifier then does not matter, exactly as a
  // private member would be nameable there.  libstdc++'s _Hashtable
  // derives PRIVATELY from _Hashtable_alloc and befriends its _Insert /
  // _Insert_base mixins, whose members convert __hashtable& to
  // _Hashtable_alloc& when constructing an _AllocNode; without this rule
  // the conversion is rejected and the mixin member's body is dropped.
  // Whether R occurs in a friend of \p cls.
  const auto in_friend_of = [this](const struct_typet &cls)
  {
    const irept::subt &friends = cls.find(ID_C_friends).get_sub();
    for(const auto &friend_symb : friends)
    {
      const auto friend_scope_it =
        cpp_scopes.id_map.find(friend_symb.get(ID_identifier));
      const std::string friend_id = id2string(
        friend_scope_it != cpp_scopes.id_map.end()
          ? friend_scope_it->second->identifier
          : friend_symb.get(ID_identifier));
      // Walk both the current scope chain and the recorded point of
      // use ([class.access]): overload resolution judges argument
      // conversions with the current scope moved into the candidate's
      // class, so the caller's (possibly friend) context is only
      // available through access_judgment_scope.
      cpp_scopet *chains[2] = {
        cpp_scopes.current_scope_ptr, access_judgment_scope};
      for(cpp_scopet *chain_start : chains)
      {
        if(chain_start == nullptr)
          continue;
        for(cpp_scopet *pscope = chain_start; !pscope->is_root_scope();
            pscope = &pscope->get_parent())
        {
          const std::string scope_id = id2string(pscope->identifier);
          if(scope_id == friend_id)
            return true;
          // A friend declared as a class template befriends every
          // instantiation ([temp.friend]); the friend scope points to
          // the template ("...tag-B"), the current scope to an instance
          // ("...tag-B<int>").
          if(
            scope_id.size() > friend_id.size() &&
            scope_id.compare(0, friend_id.size(), friend_id) == 0 &&
            scope_id[friend_id.size()] == '<')
          {
            return true;
          }
        }
      }
    }
    return false;
  };
  if(in_friend_of(from))
    return true;

  // [class.access.base]/4.3: if R occurs in a member or friend of a class P
  // derived from N, a protected base of N is accessible as well (an invented
  // public member of B is then a protected member of N, hence a member of
  // P); a private one is not (its invented member has no access in P).
  bool in_member_of_derived = false;
  {
    cpp_scopet *chains[2] = {
      cpp_scopes.current_scope_ptr, access_judgment_scope};
    for(cpp_scopet *chain_start : chains)
    {
      if(chain_start == nullptr || in_member_of_derived)
        continue;
      for(cpp_scopet *scope = chain_start; !scope->is_root_scope();
          scope = &scope->get_parent())
      {
        if(!scope->is_class())
          continue;
        const symbolt *scope_symbol = symbol_table.lookup(scope->identifier);
        if(
          scope_symbol != nullptr && scope_symbol->type.id() == ID_struct &&
          subtype_typecast(to_struct_type(scope_symbol->type), from))
        {
          in_member_of_derived = true;
          break;
        }
      }
    }
  }
  // ... or in a FRIEND of such a class P (only looked for when a protected
  // edge needs it: it scans the classes derived from N)
  std::optional<bool> in_friend_of_derived;
  const auto in_member_or_friend_of_derived = [&]()
  {
    if(in_member_of_derived)
      return true;
    if(!in_friend_of_derived.has_value())
    {
      in_friend_of_derived = false;
      for(const auto &entry : symbol_table.symbols)
      {
        const symbolt &cls = entry.second;
        if(
          !cls.is_type || cls.type.id() != ID_struct ||
          cls.type.get(ID_name) == from.get(ID_name) ||
          cls.type.find(ID_C_friends).get_sub().empty())
        {
          continue;
        }
        const struct_typet &p_type = to_struct_type(cls.type);
        if(subtype_typecast(p_type, from) && in_friend_of(p_type))
        {
          in_friend_of_derived = true;
          break;
        }
      }
    }
    return *in_friend_of_derived;
  };
  const auto edge_accessible = [&](const irept &base)
  {
    const irep_idt &access = base.get(ID_access);
    return access == ID_public ||
           (access == ID_protected && in_member_or_friend_of_derived());
  };

  // [class.access.base]/4.1, /4.4: walk the inheritance chain; every edge
  // must be public (or protected, per /4.3).
  for(const auto &b : from.bases())
  {
    if(b.type().id() != ID_struct_tag)
      continue;

    const struct_typet &base_struct = follow_tag(to_struct_tag_type(b.type()));

    if(base_struct.get(ID_name) == to.get(ID_name))
      return edge_accessible(b);

    if(base_publicly_accessible(base_struct, to))
      return edge_accessible(b);
  }

  return false;
}

void cpp_typecheckt::make_ptr_typecast(
  exprt &expr,
  const pointer_typet &dest_type,
  bool static_virtual_base_offset,
  bool direct_base)
{
  typet src_type = expr.type();

  PRECONDITION(src_type.id() == ID_pointer);

  const struct_typet &src_struct =
    follow_tag(to_struct_tag_type(to_pointer_type(src_type).base_type()));

  const struct_typet &dest_struct =
    follow_tag(to_struct_tag_type(dest_type.base_type()));

  // N5008 [class.derived.general]/2 recovery interplay: when a class's base
  // list was partially recovered during template instantiation (a base
  // specifier whose resolution failed was dropped -- see
  // typecheck_compound_bases), a member initializer of a dropped base can still
  // request a derived-to-base cast here.  The relation is then not derivable
  // from the recorded bases; crashing the whole front end on the precondition
  // helps nobody.  Degrade to an offset-0 reinterpret (the base-at-offset-0
  // layout CBMC uses for a sole base), keeping the instantiation alive; the
  // enclosing system-header leniency reports or havocs the affected member as
  // appropriate.
  if(!(subtype_typecast(src_struct, dest_struct) ||
       subtype_typecast(dest_struct, src_struct)))
  {
    expr = typecast_exprt{expr, dest_type};
    return;
  }

  // For upcasts (derived* -> base*) and downcasts (base* -> derived*),
  // adjust the pointer offset when the base class is not the first base
  // (i.e., its members don't start at offset 0 in the derived class's
  // flat struct layout).
  const struct_typet *derived = nullptr;
  const struct_typet *base = nullptr;
  bool is_upcast = false;
  if(subtype_typecast(src_struct, dest_struct))
  {
    derived = &src_struct;
    base = &dest_struct;
    is_upcast = true;
  }
  else
  {
    derived = &dest_struct;
    base = &src_struct;
    is_upcast = false;
  }

  {
    // Where does the base subobject start in the derived class's layout?
    // N5008 [conv.ptr]/3, [expr.static.cast]/11: the result designates the
    // base class subobject; a program that needs the conversion to an
    // AMBIGUOUS base (a non-virtual base occurring more than once in the
    // lattice, [class.mi]/4) is ill-formed.  Components of the derived
    // class's virtual bases carry ID_C_virtual_base -- the base is then
    // reached through a virtual base.
    const namespacet ns(symbol_table);
    auto subobjects = base_subobjects(*derived, base->get(ID_name));
    if(direct_base && subobjects.size() > 1)
    {
      // [class.base.init]/2, [class.dtor]/13: the direct (or virtual) base
      // subobject, the one reached through no other base class
      subobjects.erase(
        std::remove_if(
          subobjects.begin(),
          subobjects.end(),
          [](const base_subobjectt &subobject)
          { return subobject.path.size() != 1; }),
        subobjects.end());
    }
    if(subobjects.size() > 1)
    {
      error().source_location = expr.find_source_location();
      error() << "conversion between '" << to_string(src_type) << "' and '"
              << to_string(dest_type) << "' through the ambiguous base class '"
              << lookup(base->get(ID_name)).pretty_name << "'" << eom;
      throw 0;
    }
    std::optional<bytest> base_offset;
    irep_idt through_virtual_base;
    if(!subobjects.empty())
    {
      base_offset = subobjects.front().offset;
      through_virtual_base = subobjects.front().virtual_base;
    }

    if(base_offset.has_value())
    {
      if(through_virtual_base.empty() || static_virtual_base_offset)
      {
        // a non-virtual base subobject (or a virtual base of THIS complete
        // object): static offset
        if(*base_offset != bytest{0})
        {
          exprt char_ptr =
            typecast_exprt(expr, pointer_type(unsigned_char_type()));
          exprt offset_expr = from_integer(
            is_upcast ? base_offset->get() : -base_offset->get(),
            pointer_diff_type());
          expr = typecast_exprt(plus_exprt(char_ptr, offset_expr), dest_type);
          return;
        }
      }
      else if(is_upcast)
      {
        // Itanium C++ ABI 2.5.2: a virtual base's position depends on the
        // most derived object; read its offset from the vtable of the
        // derived class (`@vbase_offset::<V>' in `virtual_table::<derived>',
        // reached through the derived class's virtual pointer), and add the
        // static position of the base within that virtual base's
        // non-virtual part.
        const irep_idt derived_id = derived->get(ID_name);
        const irep_idt vtptr_name = vtable_pointer_component(derived_id);
        const irep_idt vt_name = "virtual_table::" + id2string(derived_id);
        const symbolt *vt_symbol = symbol_table.lookup(vt_name);
        std::optional<bytest> vbase_start;
        for(const auto &comp : derived->components())
        {
          if(
            comp.get(ID_C_virtual_base) != through_virtual_base ||
            comp.type().id() == ID_code || comp.get_bool(ID_is_type) ||
            comp.get_bool(ID_is_static))
          {
            continue;
          }
          const auto off = member_offset(*derived, comp.get_name(), ns);
          if(
            off.has_value() &&
            (!vbase_start.has_value() || *off < *vbase_start))
            vbase_start = off;
        }
        const struct_typet::componentt *vptr_comp = nullptr;
        for(const auto &c : derived->components())
          if(c.get_name() == vtptr_name)
            vptr_comp = &c;
        const irep_idt entry_name = id2string(vt_name) + "::@vbase_offset::" +
                                    id2string(through_virtual_base);
        if(
          vptr_comp != nullptr && vt_symbol != nullptr &&
          vt_symbol->type.id() == ID_struct && vbase_start.has_value() &&
          to_struct_type(vt_symbol->type).has_component(entry_name))
        {
          const exprt derived_ptr =
            typecast_exprt(expr, pointer_type(struct_tag_typet(derived_id)));
          member_exprt vptr(
            dereference_exprt(derived_ptr),
            vptr_comp->get_name(),
            vptr_comp->type());
          typecast_exprt vt_view(vptr, pointer_type(struct_tag_typet(vt_name)));
          member_exprt vbase_offset(
            dereference_exprt(vt_view), entry_name, pointer_diff_type());
          exprt char_ptr =
            typecast_exprt(expr, pointer_type(unsigned_char_type()));
          exprt within_vbase = from_integer(
            (*base_offset - *vbase_start).get(), pointer_diff_type());
          expr = typecast_exprt(
            plus_exprt(char_ptr, plus_exprt(vbase_offset, within_vbase)),
            dest_type);
          return;
        }
      }
      // a downcast from a virtual base has no static offset
      // ([expr.static.cast]/2 forbids it; dynamic_cast is modelled
      // elsewhere): plain retyping
    }
  }

  expr = typecast_exprt(expr, dest_type);
}

/// The identifier of the first template parameter of the template symbol
/// \p symbol, or the empty identifier
static irep_idt first_template_parameter(const symbolt &symbol)
{
  const auto &tt =
    static_cast<const template_typet &>(symbol.type.find(ID_template_type));
  if(tt.template_parameters().empty())
    return irep_idt{};
  const auto &cp = tt.template_parameters().front();
  return cp.id() == ID_type ? cp.type().get(ID_identifier)
                            : cp.get(ID_identifier);
}

void cpp_typecheckt::index_template_by_first_parameter(const symbolt &symbol)
{
  if(!symbol.type.get_bool(ID_is_template))
    return;
  const irep_idt first = first_template_parameter(symbol);
  if(!first.empty())
    templates_by_first_parameter[id2string(first)] = symbol.name;
}

/// The template symbol whose first template parameter has the identifier
/// \p param_id, or nullptr.  Template-parameter identifiers carry their
/// (numbered) template scope, so at most one template declares a given one.
/// A whole-symbol-table scan per completed class-template instance took a
/// third of the type-checking time of large translation units
/// (goto_instrument_parse_options.cpp); the answers are cached and
/// confirmed on use, and a miss rescans.  The templates declared later are
/// added to the cache as they are created (index_template_by_first_parameter):
/// the member templates of each new class template instance missed, and the
/// rescans took a tenth of the type-checking time of jbmc_parse_options.cpp.
symbolt *
cpp_typecheckt::template_by_first_parameter(const std::string &param_id)
{
  const auto lookup_cached = [this, &param_id]() -> symbolt *
  {
    const auto it = templates_by_first_parameter.find(param_id);
    if(it == templates_by_first_parameter.end())
      return nullptr;
    symbolt *s = symbol_table.get_writeable(it->second);
    return s != nullptr && s->type.get_bool(ID_is_template) ? s : nullptr;
  };
  if(symbolt *s = lookup_cached())
  {
    // the template's parameters may have been replaced since (a
    // declaration followed by the definition): confirm
    if(id2string(first_template_parameter(*s)) == param_id)
      return s;
  }
  // a miss (or a stale entry): rescan -- template symbols change their
  // parameters when a declaration is followed by the definition
  ++templates_by_first_parameter_scanned;
  templates_by_first_parameter.clear();
  for(const auto &tsp : symbol_table)
  {
    if(!tsp.second.type.get_bool(ID_is_template))
      continue;
    const irep_idt cp_id = first_template_parameter(tsp.second);
    if(!cp_id.empty())
      templates_by_first_parameter.emplace(id2string(cp_id), tsp.first);
  }
  const auto it = templates_by_first_parameter.find(param_id);
  return it == templates_by_first_parameter.end()
           ? nullptr
           : symbol_table.get_writeable(it->second);
}

/// N5008 [class.copy.assign]/7: whether the implicitly-declared copy
/// assignment operator of \p type is defined as deleted -- a non-static data
/// member of const non-class type or of reference type, or a direct base
/// class whose copy assignment operator is deleted (a component without
/// access).  The rules for member classes, ambiguity and access are not
/// modelled.
bool cpp_typecheckt::implicit_copy_assignment_is_deleted(
  const struct_typet &type)
{
  for(const auto &c : type.components())
  {
    if(
      c.get_bool(ID_from_base) || c.get_bool(ID_is_static) ||
      c.get_bool(ID_is_type) || c.type().id() == ID_code || c.get_is_padding())
    {
      continue;
    }
    if(is_reference(c.type()) || is_rvalue_reference(c.type()))
      return true;
    if(
      c.type().get_bool(ID_C_constant) && c.type().id() != ID_struct_tag &&
      c.type().id() != ID_union_tag)
    {
      return true;
    }
  }
  for(const auto &b : type.bases())
  {
    if(b.type().id() != ID_struct_tag)
      continue;
    const symbolt *base = symbol_table.lookup(b.type().get(ID_identifier));
    if(base == nullptr || base->type.id() != ID_struct)
      continue;
    for(const auto &c : to_struct_type(base->type).components())
    {
      if(
        c.get_base_name() != "operator=" || c.get_bool(ID_from_base) ||
        c.get_bool(ID_is_static) || c.type().id() != ID_code)
      {
        continue;
      }
      const auto &parameters = to_code_type(c.type()).parameters();
      if(
        parameters.size() == 2 && is_reference(parameters[1].type()) &&
        !is_rvalue_reference(parameters[1].type()) &&
        to_reference_type(parameters[1].type())
            .base_type()
            .get(ID_identifier) == base->name &&
        c.get(ID_access) == ID_noaccess)
      {
        return true;
      }
    }
  }
  return false;
}
