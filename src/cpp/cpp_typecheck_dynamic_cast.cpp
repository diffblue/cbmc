/*******************************************************************\

Module: C++ Language Type Checking

Author: Kiro

\*******************************************************************/

/// \file
/// C++ Language Type Checking: the run-time check of dynamic_cast

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/std_expr.h>
#include <util/symbol_table_base.h>

#include "cpp_typecheck.h"

#include <algorithm>
#include <set>

/// The vtable pointer component of class \p cls at byte offset \p offset,
/// or nullptr.
static const struct_typet::componentt *vtable_pointer_at(
  const struct_typet &cls,
  const bytest &offset,
  const namespacet &ns)
{
  for(const auto &c : cls.components())
  {
    if(!c.get_bool(ID_is_vtptr))
      continue;
    const auto o = member_offset(cls, c.get_name(), ns);
    if(o.has_value() && *o == offset)
      return &c;
  }
  return nullptr;
}

/// The vtable pointer of class \p cls that the subobject of a pointer to
/// \p cls reads to find the most derived object (the first one in the
/// layout), or nullptr; its byte offset in \p offset.
static const struct_typet::componentt *first_vtable_pointer(
  const struct_typet &cls,
  bytest &offset,
  const namespacet &ns)
{
  const struct_typet::componentt *vptr = nullptr;
  for(const auto &c : cls.components())
  {
    if(!c.get_bool(ID_is_vtptr))
      continue;
    const auto o = member_offset(cls, c.get_name(), ns);
    if(o.has_value() && (vptr == nullptr || *o < offset))
    {
      vptr = &c;
      offset = *o;
    }
  }
  return vptr;
}

/// N5008 [class.virtual], [intro.object]/2: the candidates for the most
/// derived object of the object of class A that the pointer \p v points to.
/// For each class D of the translation unit that \p candidate accepts and
/// each of its A subobjects (also within virtual bases: their offsets in a
/// complete D object are fixed), v points to that subobject of a D object
/// iff its vtable pointer holds the value a complete D installs there.
/// \return the cases, grouped by class D, or nothing if A has no vtable
///   pointer or two A subobjects of a class share their vtable
std::optional<std::vector<cpp_typecheckt::most_derived_classt>>
cpp_typecheckt::most_derived_classes(
  const exprt &v,
  const std::function<bool(const struct_typet &)> &candidate)
{
  const irep_idt a_tag =
    to_struct_tag_type(to_pointer_type(v.type()).base_type()).get_identifier();
  const namespacet ns{symbol_table};

  const symbolt &a_symbol = lookup(a_tag);
  const struct_typet &a_struct = to_struct_type(a_symbol.type);
  // the vtable pointer of the A subobject: A's first one
  bytest a_vptr_offset{0};
  const struct_typet::componentt *a_vptr =
    first_vtable_pointer(a_struct, a_vptr_offset, ns);
  if(a_vptr == nullptr)
    return {};

  const exprt v_vptr = member_exprt{
    dereference_exprt{v, struct_tag_typet{a_tag}},
    a_vptr->get_name(),
    a_vptr->type()};

  std::vector<most_derived_classt> result;
  for(const auto &entry : symbol_table)
  {
    const symbolt &d_symbol = entry.second;
    if(
      !d_symbol.is_type || d_symbol.type.id() != ID_struct ||
      to_struct_type(d_symbol.type).is_incomplete())
    {
      continue;
    }
    const struct_typet &d_struct = to_struct_type(d_symbol.type);
    auto a_subobjects = base_subobjects(d_struct, a_tag);
    if(a_subobjects.empty() || !candidate(d_struct))
      continue;
    most_derived_classt d_class{d_symbol, {}};
    std::vector<exprt> values_seen;
    for(auto &a_subobject : a_subobjects)
    {
      const auto *d_vptr =
        vtable_pointer_at(d_struct, a_subobject.offset + a_vptr_offset, ns);
      if(d_vptr == nullptr)
        return {};
      const exprt vptr_value = vtable_pointer_value(d_symbol, *d_vptr);
      if(vptr_value.is_nil())
        return {};
      // two A subobjects sharing a table cannot be told apart
      for(const auto &seen : values_seen)
      {
        if(seen == vptr_value)
          return {};
      }
      values_seen.push_back(vptr_value);
      exprt is_d = equal_exprt{
        v_vptr, typecast_exprt::conditional_cast(vptr_value, v_vptr.type())};
      d_class.subobjects.emplace_back(std::move(a_subobject), std::move(is_d));
    }
    result.push_back(std::move(d_class));
  }
  return result;
}

/// N5008 [expr.dynamic.cast]/9: `dynamic_cast<C *>(v)` for a pointer v to a
/// polymorphic class A, C not a base of A.  The result depends on the most
/// derived object v points into (most_derived_classes): for a D object whose
/// A subobject v points to, it is the C object derived from that subobject
/// (/9.1), else D's unique public C base (/9.2), else null (/9.3, /10).  A
/// null v yields null (/4).  For a vtable pointer matching no class of the
/// translation unit (an object of a class defined elsewhere), the result is
/// a nondeterministic choice between the unadjusted pointer and null.
/// \return the expression replacing \p check, or nil if subobjects cannot be
///   told apart by their vtable pointers
exprt cpp_typecheckt::runtime_dynamic_cast(const exprt &check)
{
  const exprt &v = to_unary_expr(check).op();
  const pointer_typet &result_type = to_pointer_type(check.type());
  const irep_idt a_tag =
    to_struct_tag_type(to_pointer_type(v.type()).base_type()).get_identifier();
  // [expr.dynamic.cast]/8: to `void *', the most derived object itself
  const bool to_most_derived = result_type.base_type().id() == ID_empty;
  const irep_idt c_tag =
    to_most_derived
      ? irep_idt{}
      : to_struct_tag_type(result_type.base_type()).get_identifier();

  const struct_typet &a_struct = to_struct_type(lookup(a_tag).type);
  // [expr.dynamic.cast]/9: v must point to a public base subobject (not for
  // the cast to `void *', /8)
  const auto d_classes = most_derived_classes(
    v,
    [&](const struct_typet &d_struct) {
      return to_most_derived || base_publicly_accessible(d_struct, a_struct);
    });
  if(!d_classes.has_value())
    return nil_exprt{};

  const source_locationt &location = check.source_location();

  // the cases, one per candidate most derived class
  std::vector<std::pair<exprt, exprt>> cases;
  for(const auto &d_class : *d_classes)
  {
    const struct_typet &d_struct = to_struct_type(d_class.symbol.type);
    const auto c_subobjects = to_most_derived
                                ? std::vector<base_subobjectt>{}
                                : base_subobjects(d_struct, c_tag);
    const bool c_public =
      to_most_derived ||
      base_publicly_accessible(d_struct, to_struct_type(lookup(c_tag).type));
    // In a complete D object every subobject, also one within a virtual
    // base, is at a fixed offset (base_subobjects gives the offsets in D's
    // complete layout), so each A subobject is a case of its own,
    // recognized by the value D installs in its vtable pointer.
    for(const auto &[a_subobject, is_d] : d_class.subobjects)
    {
      const bytest a_offset = a_subobject.offset;

      // /9.1: the C objects derived from this A subobject -- C is the most
      // derived class itself, or a C subobject whose base path leads to
      // this A subobject; /9.2: otherwise D's unique public C base
      std::vector<bytest> derived_from_a;
      for(const auto &c_subobject : c_subobjects)
      {
        const bool contains =
          c_subobject.path.empty() ||
          (c_subobject.virtual_base == a_subobject.virtual_base &&
           c_subobject.path.size() <= a_subobject.path.size() &&
           std::equal(
             c_subobject.path.begin(),
             c_subobject.path.end(),
             a_subobject.path.begin()));
        if(contains)
          derived_from_a.push_back(c_subobject.offset);
      }
      std::optional<bytest> c_offset;
      if(to_most_derived)
        c_offset = bytest{0};
      else if(derived_from_a.size() == 1 && c_public)
        c_offset = derived_from_a.front();
      else if(derived_from_a.empty() && c_subobjects.size() == 1 && c_public)
        c_offset = c_subobjects.front().offset;

      exprt result = null_pointer_exprt{result_type};
      if(c_offset.has_value())
      {
        const pointer_typet byte_pointer = pointer_type(unsigned_char_type());
        result = typecast_exprt{
          plus_exprt{
            typecast_exprt{v, byte_pointer},
            from_integer(*c_offset - a_offset, signed_size_type())},
          result_type};
      }
      cases.emplace_back(is_d, result);
    }
  }

  // an object of a class the translation unit does not define
  exprt otherwise = if_exprt{
    side_effect_expr_nondett{bool_typet{}, location},
    typecast_exprt{v, result_type},
    null_pointer_exprt{result_type}};
  for(auto it = cases.rbegin(); it != cases.rend(); ++it)
    otherwise = if_exprt{it->first, it->second, otherwise};
  exprt result = if_exprt{
    equal_exprt{v, null_pointer_exprt{to_pointer_type(v.type())}},
    null_pointer_exprt{result_type},
    otherwise};
  result.add_source_location() = location;
  return result;
}

/// N5008 [expr.typeid]/4: the `std::type_info` object of the dynamic type of
/// the glvalue `*v`, for a pointer v to a polymorphic class A (see
/// dynamic_type_info).  As for dynamic_cast (runtime_dynamic_cast), the most
/// derived object is recognized by the value of the vtable pointer of the A
/// subobject: for each class D of the translation unit and each of its A
/// subobjects, the value a complete D object installs there means the
/// dynamic type D.  [class.cdtor]/5: while a base B of a complete object is
/// constructed or destroyed, the A subobject's vtable pointer holds B's
/// tables (a construction vtable when B has virtual bases), and the dynamic
/// type is B.  A value two classes share (a repeated base subobject that
/// uses the table of its direct base's complete object) yields either.  For
/// a vtable pointer matching no class of the translation unit (an object of
/// a class defined elsewhere) the result is the static type A, the previous
/// model.
/// \return the expression replacing \p query, a pointer to `const
///   std::type_info`
exprt cpp_typecheckt::runtime_typeid(const exprt &query)
{
  const exprt &v = to_unary_expr(query).op();
  const pointer_typet &result_type = to_pointer_type(query.type());
  const irep_idt a_tag =
    to_struct_tag_type(to_pointer_type(v.type()).base_type()).get_identifier();
  const source_locationt &location = query.source_location();
  const namespacet ns{symbol_table};

  const auto type_info_address = [&](const irep_idt &class_id)
  {
    return typecast_exprt::conditional_cast(
      address_of_exprt{type_info_object(struct_tag_typet{class_id}, location)},
      result_type);
  };

  const struct_typet &a_struct = to_struct_type(lookup(a_tag).type);
  bytest a_vptr_offset{0};
  const struct_typet::componentt *a_vptr =
    first_vtable_pointer(a_struct, a_vptr_offset, ns);
  if(a_vptr == nullptr)
    return type_info_address(a_tag);
  const exprt v_vptr = member_exprt{
    dereference_exprt{v, struct_tag_typet{a_tag}},
    a_vptr->get_name(),
    a_vptr->type()};

  // the classes each vtable pointer value identifies, in a fixed order
  std::vector<std::pair<exprt, std::set<irep_idt>>> cases;
  const auto add_case = [&cases](const exprt &value, const irep_idt &class_id)
  {
    for(auto &c : cases)
    {
      if(c.first == value)
      {
        c.second.insert(class_id);
        return;
      }
    }
    cases.emplace_back(value, std::set<irep_idt>{class_id});
  };
  std::vector<irep_idt> classes;
  for(const auto &entry : symbol_table)
  {
    const symbolt &d_symbol = entry.second;
    if(
      d_symbol.is_type && d_symbol.type.id() == ID_struct &&
      !to_struct_type(d_symbol.type).is_incomplete() &&
      !base_subobjects(to_struct_type(d_symbol.type), a_tag).empty())
    {
      classes.push_back(d_symbol.name);
    }
  }
  std::sort(
    classes.begin(),
    classes.end(),
    [](const irep_idt &a, const irep_idt &b)
    { return id2string(a) < id2string(b); });
  for(const irep_idt &d_tag : classes)
  {
    const symbolt &d_symbol = lookup(d_tag);
    const struct_typet &d_struct = to_struct_type(d_symbol.type);
    for(const auto &a_subobject : base_subobjects(d_struct, a_tag))
    {
      const auto *d_vptr =
        vtable_pointer_at(d_struct, a_subobject.offset + a_vptr_offset, ns);
      if(d_vptr == nullptr)
        continue;
      const exprt vptr_value = vtable_pointer_value(d_symbol, *d_vptr);
      if(vptr_value.is_not_nil())
        add_case(vptr_value, d_tag);
    }
    // [class.cdtor]/5: the construction vtables of D's bases that have
    // virtual bases (Itanium C++ ABI 2.6.2)
    for(const irep_idt &b_tag : construction_vtable_bases(d_tag))
    {
      if(std::find(classes.begin(), classes.end(), b_tag) == classes.end())
        continue;
      for(const auto &install : construction_vtable_installs(d_symbol, b_tag))
        add_case(install.second, b_tag);
    }
  }

  exprt result = type_info_address(a_tag);
  for(auto it = cases.rbegin(); it != cases.rend(); ++it)
  {
    exprt dynamic_type = nil_exprt{};
    for(const irep_idt &class_id : it->second)
    {
      dynamic_type = dynamic_type.is_nil()
                       ? type_info_address(class_id)
                       : if_exprt{
                           side_effect_expr_nondett{bool_typet{}, location},
                           type_info_address(class_id),
                           dynamic_type};
    }
    result = if_exprt{
      equal_exprt{
        v_vptr, typecast_exprt::conditional_cast(it->first, v_vptr.type())},
      dynamic_type,
      result};
  }
  result.add_source_location() = location;
  return result;
}

/// Whether \p expr contains a run-time type query (`cpp_runtime_dynamic_cast`,
/// `cpp_runtime_typeid`), also as the deallocated object of a
/// delete-expression
static bool has_runtime_type_query(const exprt &expr)
{
  if(
    expr.id() == ID_cpp_runtime_dynamic_cast ||
    expr.id() == ID_cpp_runtime_typeid)
  {
    return true;
  }
  const irept &deallocated = expr.find("#deallocated_object");
  if(deallocated.is_not_nil())
    return true;
  for(const auto &op : expr.operands())
    if(has_runtime_type_query(op))
      return true;
  return false;
}

void cpp_typecheckt::resolve_runtime_type_queries(exprt &expr)
{
  for(auto &op : expr.operands())
    resolve_runtime_type_queries(op);
  // a delete-expression's deallocated object (typecheck_expr_delete), a
  // named sub-expression
  if(expr.find("#deallocated_object").is_not_nil())
    resolve_runtime_type_queries(
      static_cast<exprt &>(expr.add("#deallocated_object")));
  if(expr.id() == ID_cpp_runtime_typeid)
  {
    expr = runtime_typeid(expr);
    return;
  }
  if(expr.id() != ID_cpp_runtime_dynamic_cast)
    return;
  exprt resolved = runtime_dynamic_cast(expr);
  if(resolved.is_nil())
  {
    // the previous model: a sound over-approximation of both outcomes
    const exprt &v = to_unary_expr(expr).op();
    resolved = if_exprt{
      side_effect_expr_nondett{bool_typet{}, expr.source_location()},
      typecast_exprt{v, expr.type()},
      null_pointer_exprt{to_pointer_type(expr.type())}};
    resolved.add_source_location() = expr.source_location();
  }
  expr = std::move(resolved);
}

void cpp_typecheckt::resolve_runtime_type_queries()
{
  std::vector<irep_idt> names;
  for(const auto &entry : symbol_table)
  {
    if(
      !entry.second.is_type && entry.second.value.is_not_nil() &&
      has_runtime_type_query(entry.second.value))
    {
      names.push_back(entry.first);
    }
  }
  for(const auto &name : names)
    resolve_runtime_type_queries(symbol_table.get_writeable_ref(name).value);
}
