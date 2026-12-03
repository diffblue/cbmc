/*******************************************************************\

Module: C++ Language Type Checking

Author: Daniel Kroening, kroening@cs.cmu.edu

\*******************************************************************/

/// \file
/// C++ Language Type Checking

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/prefix.h>
#include <util/simplify_expr.h>
#include <util/symbol_table_base.h>

#include "cpp_convert_type.h"
#include "cpp_member_function_pointer.h"
#include "cpp_sfinae_context.h"
#include "cpp_typecheck.h"
#include "cpp_typecheck_fargs.h"
#include "itanium_abi_cpp_zero_initializer.h"

#include <functional>
#include <optional>

std::optional<exprt> cpp_typecheckt::build_init_list_argument(
  const typet &target_type,
  const exprt &init_list)
{
  if(target_type.id() != ID_struct_tag)
    return {};

  if(!has_viable_init_list_constructor(target_type, init_list))
    return {};

  // Find the initializer_list<U> parameter type of the (non-explicit)
  // initializer-list constructor.
  const struct_typet &struct_type = follow_tag(to_struct_tag_type(target_type));
  irep_idt il_tag_id;
  for(const auto &c : struct_type.components())
  {
    if(c.type().id() != ID_code || c.get_bool(ID_from_base))
      continue;
    const code_typet &code_type = to_code_type(c.type());
    if(code_type.return_type().id() != ID_constructor)
      continue;
    const auto &params = code_type.parameters();
    if(params.size() <= 1)
      continue;
    for(const auto &p : params)
    {
      if(p.get_this())
        continue;
      typet pt = p.type();
      if(is_reference(pt))
        pt = to_pointer_type(pt).base_type();
      if(
        pt.id() == ID_struct_tag &&
        id2string(to_struct_tag_type(pt).get_identifier())
            .find("tag-initializer_list<") != std::string::npos)
      {
        il_tag_id = to_struct_tag_type(pt).get_identifier();
      }
      break;
    }
    if(!il_tag_id.empty())
      break;
  }

  if(il_tag_id.empty())
    return {};

  return build_initializer_list_value(struct_tag_typet{il_tag_id}, init_list);
}

/// Build a `std::initializer_list<E>` value from a braced-init-list, per N5008
/// [dcl.init.list]/5: a backing `const E[N]` array is synthesised from the list
/// elements and the initializer_list object is constructed to refer to it (its
/// layout, see initializer_list_extent).  \p il_type must be a
/// `std::initializer_list<E>` struct-tag type.
typet cpp_typecheckt::initializer_list_element_type(
  const struct_tag_typet &il_type)
{
  for(const auto &m : follow_tag(il_type).components())
  {
    if(
      m.type().id() == ID_code || m.get_bool(ID_is_type) ||
      m.get_bool(ID_is_static) || m.get_is_padding())
      continue;
    if(m.type().id() != ID_pointer)
      return typet(ID_nil);
    typet elem_type = to_pointer_type(m.type()).base_type();
    elem_type.remove(ID_C_constant);
    return elem_type;
  }
  return typet(ID_nil);
}

/// The second data member of a `std::initializer_list` over the \p n
/// elements of \p array.  N5008 [initializer.list.syn]/1 leaves the layout to
/// the implementation: libstdc++ and libc++ store the size, the MSVC STL a
/// pointer past the last element (`const _Elem *_First, *_Last;`).
exprt cpp_typecheckt::initializer_list_extent(
  const exprt &array,
  const typet &element_type,
  std::size_t n,
  const typet &member_type)
{
  if(member_type.id() == ID_pointer)
  {
    address_of_exprt end{
      index_exprt{array, from_integer(n, c_index_type()), element_type}};
    end.type() = member_type;
    return std::move(end);
  }
  return from_integer(n, member_type);
}

std::optional<exprt> cpp_typecheckt::build_initializer_list_value(
  const struct_tag_typet &il_type,
  const exprt &init_list)
{
  const struct_typet &il_struct = follow_tag(il_type);

  // The std::initializer_list<U> layout is a begin pointer followed by a
  // size or an end pointer; extract the element type U from the begin
  // pointer.
  // a default-constructed typet is NOT nil (empty id); the is_nil()
  // test below needs an explicit nil
  typet elem_type(ID_nil);
  const struct_typet::componentt *ptr_comp = nullptr;
  const struct_typet::componentt *size_comp = nullptr;
  for(const auto &m : il_struct.components())
  {
    if(
      m.type().id() == ID_code || m.get_bool(ID_is_type) ||
      m.get_bool(ID_is_static) || m.get_is_padding())
      continue;
    if(!ptr_comp)
    {
      ptr_comp = &m;
      if(m.type().id() == ID_pointer)
      {
        elem_type = to_pointer_type(m.type()).base_type();
        elem_type.remove(ID_C_constant);
      }
    }
    else if(!size_comp)
      size_comp = &m;
  }

  if(elem_type.is_nil() || ptr_comp == nullptr || size_comp == nullptr)
    return {};

  try
  {
    exprt::operandst typed_elems;
    for(const auto &op : init_list.operands())
    {
      exprt val = op;
      typecheck_expr(val);
      implicit_typecast(val, elem_type);
      typed_elems.push_back(std::move(val));
    }

    const std::size_t n = typed_elems.size();
    auto arr_type = array_typet{elem_type, from_integer(n, size_type())};
    std::optional<exprt> prefix;
    symbol_exprt arr_ref = initializer_list_backing_array(
      std::move(typed_elems),
      arr_type,
      init_list.source_location(),
      true,
      prefix);
    arr_ref.type() = arr_type;

    // all-zero start so that the layout's padding components are present
    auto il_val_opt = zero_struct_value(il_type, init_list.source_location());
    if(!il_val_opt.has_value())
      return {};
    struct_exprt &il_val = *il_val_opt;
    index_exprt first{arr_ref, from_integer(0, c_index_type()), elem_type};
    address_of_exprt addr{first};
    addr.type() = ptr_comp->type();
    set_struct_member_value(il_val, il_struct, *ptr_comp, addr);
    set_struct_member_value(
      il_val,
      il_struct,
      *size_comp,
      initializer_list_extent(arr_ref, elem_type, n, size_comp->type()));
    il_val.add_source_location() = init_list.source_location();
    return sequence_before(
      std::move(prefix), std::move(il_val), init_list.source_location());
  }
  catch(...)
  {
    // element conversion failed
    return {};
  }
}

std::optional<exprt> cpp_typecheckt::default_member_initializer_value(
  const struct_tag_typet &struct_tag_type,
  const struct_union_typet::componentt &component,
  const source_locationt &source_location,
  bool force_constant)
{
  const irept &default_value = component.find(ID_C_default_value);
  if(default_value.is_nil())
    return {};

  // N5008 [class.mem.general]/9.6, [basic.scope.class]: the default member
  // initializer is in the scope of the class -- resolve names there.
  cpp_save_scopet save_scope(cpp_scopes);
  cpp_scopes.set_scope(struct_tag_type.get_identifier());

  exprt value = static_cast<const exprt &>(default_value);
  if(value.id() == ID_initializer_list)
  {
    // A braced default member initializer (`int x{42}`, `uint16_t b : 1
    // {false}`) list-initializes the member ([dcl.init.list]): let the
    // initializer machinery build a value of the member's type instead of
    // casting the raw list to it -- a raw initializer_list cast to a
    // bit-field has no bit-vector width, which aborted the flattener when
    // libc++'s `inline constexpr __fields ... {.__type_ = true}' reached it.
    // [dcl.init.list]/3.11 (`{}`) value-initializes the member.
    for(auto &op : value.operands())
      typecheck_expr(op);
    value = do_initializer_rec(value, component.type(), force_constant);
  }
  else
  {
    typecheck_expr(value);
    implicit_typecast(value, component.type());
  }

  // a scalar converts to a bit-field's underlying type ([conv]); the struct
  // constant's operand must have the member's (bit-field) type
  if(value.type() != component.type())
    value = typecast_exprt::conditional_cast(value, component.type());
  value.add_source_location() = source_location;
  return value;
}

/// Initialize an object with a value
/// \return whether a non-static data member of \p struct_type (not of a
///   base) is of a non-POD class type
/// \return whether \p type is an array, possibly multi-dimensional, of a
///   class type that is not POD (by \p typecheck)
static bool
is_array_of_non_pod_class(const typet &type, const cpp_typecheckt &typecheck)
{
  const typet *element = &type;
  while(element->id() == ID_array)
    element = &to_array_type(*element).element_type();
  return element != &type && element->id() == ID_struct_tag &&
         !typecheck.cpp_is_pod(*element);
}

bool cpp_typecheckt::has_non_pod_class_member(const struct_union_typet &type)
{
  for(const auto &c : type.components())
  {
    // N5008 [dcl.init.aggr]/4.2: so is an array of such a class, whose
    // elements are initialized in turn (std::array<mp_integer, 7>, CBMC's
    // own shadow_memory_util unit test, dog-fooding)
    if(
      !c.get_bool(ID_from_base) && !c.get_bool(ID_is_type) &&
      !c.get_bool(ID_is_static) &&
      ((c.type().id() == ID_struct_tag && !cpp_is_pod(c.type())) ||
       is_array_of_non_pod_class(c.type(), *this)))
    {
      return true;
    }
  }
  return false;
}

/// N5008 [dcl.init.aggr]/4-5: aggregate-initialize \p object, a class
/// without base classes or user-declared constructors, from the
/// initializer-clauses \p ops, member by member: an element of class type
/// that is not POD by its constructor (recursively, member-wise, for a
/// braced list initializing an aggregate class), any other element by an
/// assignment of its converted initializer; elements without an
/// initializer-clause from their default member initializer or
/// value-initialized.
void cpp_typecheckt::aggregate_member_initialization(
  const exprt &object,
  const struct_typet &struct_type,
  const exprt::operandst &ops,
  const source_locationt &source_location,
  code_blockt &block)
{
  // N5008 [dcl.init.aggr]/3.1: a designated-initializer-list names the
  // elements it initializes (`{.e = sec(3)}'); the others are initialized
  // as elements without an initializer (/5)
  std::map<irep_idt, exprt> designated;
  for(const auto &op : ops)
  {
    const exprt &designated_op =
      op.id() == ID_already_typechecked ? to_unary_expr(op).op() : op;
    if(designated_op.id() != ID_designated_initializer)
      continue;
    const irept &designator = designated_op.find(ID_designator);
    if(designator.get_sub().size() == 1 && designated_op.operands().size() == 1)
    {
      designated[designator.get_sub().front().get(ID_component_name)] =
        designated_op.operands().front();
    }
  }

  std::size_t idx = 0;
  for(const auto &c : struct_type.components())
  {
    if(
      c.get_bool(ID_from_base) || c.get_bool(ID_is_type) ||
      c.get_bool(ID_is_static) || c.get_is_padding() ||
      c.type().id() == ID_code)
    {
      continue;
    }
    member_exprt member{object, c.get_name(), c.type()};
    member.set(ID_C_lvalue, true);
    exprt checked_member = member;
    already_typechecked_exprt::make_already_typechecked(checked_member);

    std::optional<exprt> initializer;
    const auto designated_it = designated.find(c.get_base_name());
    if(designated_it != designated.end())
      initializer = designated_it->second;
    else if(designated.empty() && idx < ops.size())
      initializer = ops[idx++];
    else if(c.find(ID_C_default_value).is_not_nil())
      initializer = static_cast<const exprt &>(c.find(ID_C_default_value));

    // an array of a non-POD class: its elements are initialized by their
    // constructors from the initializer-clauses of the list
    // ([dcl.init.aggr]/4.2), or value-initialized ([dcl.init.aggr]/5.2)
    if(is_array_of_non_pod_class(c.type(), *this))
    {
      exprt::operandst arguments;
      if(initializer.has_value() && initializer->id() == ID_initializer_list)
      {
        for(const auto &element : initializer->operands())
          arguments.push_back(element);
      }
      else if(initializer.has_value())
        arguments.push_back(*initializer);
      auto code = cpp_constructor(source_location, checked_member, arguments);
      if(code.has_value())
        block.add(std::move(*code));
      continue;
    }

    if(c.type().id() == ID_struct_tag && !cpp_is_pod(c.type()))
    {
      exprt::operandst arguments;
      if(initializer.has_value())
      {
        const struct_typet &member_struct =
          follow_tag(to_struct_tag_type(c.type()));
        if(
          initializer->id() == ID_initializer_list &&
          member_struct.bases().empty() &&
          !has_user_declared_constructor(member_struct))
        {
          aggregate_member_initialization(
            member,
            member_struct,
            initializer->operands(),
            source_location,
            block);
          continue;
        }
        arguments.push_back(*initializer);
      }
      else
      {
        // value-initialization of the element ([dcl.init.aggr]/5.2)
        arguments.push_back(exprt{ID_initializer_list});
      }
      auto code = cpp_constructor(source_location, checked_member, arguments);
      if(code.has_value())
        block.add(std::move(*code));
      continue;
    }

    exprt value;
    if(initializer.has_value())
    {
      value = *initializer;
      if(value.id() == ID_initializer_list)
      {
        typecheck_expr(value);
        do_initializer(value, c.type(), true);
      }
      else
      {
        typecheck_expr(value);
        if(is_reference(c.type()))
          reference_initializer(value, to_reference_type(c.type()));
        else
          implicit_typecast(value, c.type());
      }
    }
    else
    {
      const auto zero = itanium_abi_cpp_zero_initializer(
        c.type(), source_location, namespacet{symbol_table});
      if(!zero.has_value())
        continue;
      value = *zero;
    }
    code_frontend_assignt assignment{member, value};
    assignment.add_source_location() = source_location;
    block.add(std::move(assignment));
  }
}

/// \return whether \p type has a constructor other than the implicitly
///   declared ones
bool cpp_typecheckt::has_user_declared_constructor(const struct_typet &type)
{
  for(const auto &c : type.components())
  {
    if(
      !c.get_bool(ID_from_base) && c.type().id() == ID_code &&
      to_code_type(c.type()).return_type().id() == ID_constructor &&
      constructor_prevents_aggregate(c))
    {
      return true;
    }
  }
  return type.get_bool("has_template_constructor") ||
         type.get_bool("has_inherited_constructor");
}

bool cpp_typecheckt::constructor_prevents_aggregate(
  const struct_union_typet::componentt &constructor) const
{
  const typet &type = constructor.type();
  if(type.get_bool("#is_implicit_ctor"))
    return false;
  if(config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP20)
    return true;
  // a deleted function is a component without access
  const bool user_provided = !type.get_bool("#explicitly_defaulted") &&
                             constructor.get(ID_access) != ID_noaccess;
  return user_provided ||
         (config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP17 &&
          constructor.get_bool(ID_is_explicit));
}

/// \return whether \p type is the placeholder `auto`, possibly with
///   cv-qualifiers (`const auto`, `auto volatile`)
static bool is_cv_placeholder(const typet &type)
{
  if(type.id() == ID_auto)
    return true;
  if(type.id() != ID_merged_type)
    return false;
  bool placeholder = false;
  for(const typet &subtype : to_type_with_subtypes(type).subtypes())
  {
    if(subtype.id() == ID_auto)
      placeholder = true;
    else if(subtype.id() != ID_const && subtype.id() != ID_volatile)
      return false;
  }
  return placeholder;
}

/// N5008 [dcl.type.auto.deduct]/4: in the copy-list-initialization `auto x =
/// {e1, ..., en}` (also with `const` or `volatile`) P is
/// `std::initializer_list<U>`, and U is deduced from each element as for a
/// function call ([temp.deduct.call]/1-2: arrays and functions decay,
/// top-level cv-qualifiers are dropped).  Each element must deduce the same
/// U.  The variable \p symbol_id is then initialized as a
/// `std::initializer_list<U>` ([dcl.init.list]/5).
/// \return false, and changes nothing, when the declared type is not the
///   placeholder alone or no `std::initializer_list` is declared
bool cpp_typecheckt::deduce_initializer_list_placeholder(
  const irep_idt &symbol_id)
{
  const symbolt &symbol = symbol_table.lookup_ref(symbol_id);
  if(!is_cv_placeholder(symbol.type))
    return false;

  // [dcl.type.auto.deduct]/4: a declaration of std::initializer_list shall
  // precede the placeholder
  bool declared = false;
  for(cpp_idt *ns : cpp_scopes.get_global_scope().lookup(
        "std", cpp_scopet::SCOPE_ONLY, cpp_idt::id_classt::NAMESPACE))
  {
    if(!static_cast<cpp_scopet *>(ns)
          ->lookup(
            "initializer_list",
            cpp_scopet::QUALIFIED,
            cpp_idt::id_classt::TEMPLATE)
          .empty())
    {
      declared = true;
    }
  }
  if(!declared)
    return false;

  exprt list = symbol.value;
  const source_locationt source_location = symbol.location;
  std::optional<typet> element_type;
  for(auto &element : list.operands())
  {
    typecheck_expr(element);
    if(element.type().id() == ID_initializer_list)
    {
      // [temp.deduct.call]/1: a nested braced-init-list deduces nothing
      error().source_location = element.source_location();
      error() << "unable to deduce 'std::initializer_list<auto>' from a "
                 "nested braced-init-list"
              << eom;
      throw 0;
    }
    typet deduced = deduce_placeholder_type(typet{ID_auto}, element, false);
    if(!element_type.has_value())
      element_type = deduced;
    else if(deduced != *element_type)
    {
      error().source_location = element.source_location();
      error() << "unable to deduce 'std::initializer_list<auto>': '"
              << to_string(*element_type) << "' and '" << to_string(deduced)
              << "' are deduced for its elements" << eom;
      throw 0;
    }
    already_typechecked_exprt::make_already_typechecked(element);
  }
  CHECK_RETURN(element_type.has_value());

  typet il_type{ID_cpp_name};
  auto &sub = il_type.get_sub();
  sub.push_back(irept{ID_scope_resolution});
  sub.push_back(cpp_namet::namet{"std", source_location});
  sub.push_back(irept{ID_scope_resolution});
  sub.push_back(cpp_namet::namet{"initializer_list", source_location});
  irept template_args{ID_template_args};
  template_args.add(ID_arguments)
    .get_sub()
    .push_back(static_cast<const irept &>(type_exprt{*element_type}));
  sub.push_back(std::move(template_args));
  il_type.add_source_location() = source_location;
  typecheck_type(il_type);
  if(il_type.id() != ID_struct_tag)
    return false;
  elaborate_class_template(il_type);

  auto value = build_initializer_list_value(to_struct_tag_type(il_type), list);
  if(!value.has_value())
    return false;

  symbolt &writable = symbol_table.get_writeable_ref(symbol_id);
  // the cv-qualifiers of `const auto' qualify the deduced type
  cpp_convert_auto(writable.type, il_type, get_message_handler());
  typecheck_type(writable.type);
  writable.value = std::move(*value);
  return true;
}

/// A sub-expression of the converted initializer \p expr that makes it not a
/// constant expression (N5008 [expr.const]/10), or nullptr: a call of a
/// function that is not constexpr ([expr.const]/10.3), an lvalue-to-rvalue
/// conversion of a variable that is neither const nor constexpr
/// ([expr.const]/10.9), an assignment or increment ([expr.const]/10.16), a
/// new-expression ([expr.const]/10.18), the address of an object with
/// automatic storage duration, which a variable with static storage duration
/// cannot hold ([expr.const]/4-6: not constexpr-representable).
/// \param expr: the initializer
/// \param symbol_table: holds the symbols \p expr refers to
/// \param constant_object: whether a variable is usable in constant
///   expressions although its type is not const-qualified
/// \param constexpr_callee: whether a constant expression may call a function
static const exprt *non_constant_subexpression(
  const exprt &expr,
  const symbol_table_baset &symbol_table,
  const std::function<bool(const irep_idt &)> &constant_object,
  const std::function<bool(const irep_idt &)> &constexpr_callee)
{
  const auto recurse = [&](const exprt &e)
  {
    return non_constant_subexpression(
      e, symbol_table, constant_object, constexpr_callee);
  };
  if(expr.id() == ID_address_of)
  {
    const exprt *root = &to_address_of_expr(expr).object();
    while(root->id() == ID_member || root->id() == ID_index)
      root = &to_multi_ary_expr(*root).op0();
    if(root->id() != ID_symbol)
      return nullptr;
    const symbolt *symbol =
      symbol_table.lookup(to_symbol_expr(*root).get_identifier());
    if(
      symbol != nullptr && !symbol->is_type && symbol->type.id() != ID_code &&
      !symbol->is_static_lifetime && !symbol->is_extern && !symbol->is_macro)
    {
      return &expr;
    }
    return nullptr;
  }
  if(expr.id() == ID_symbol)
  {
    const symbolt *symbol =
      symbol_table.lookup(to_symbol_expr(expr).get_identifier());
    if(
      symbol == nullptr || symbol->is_type || symbol->is_macro ||
      symbol->type.id() == ID_code || symbol->type.get_bool(ID_C_constant) ||
      constant_object(symbol->name))
    {
      return nullptr;
    }
    return &expr;
  }
  if(expr.id() == ID_side_effect)
  {
    const irep_idt &statement = to_side_effect_expr(expr).get_statement();
    if(statement == ID_function_call)
    {
      const exprt &function =
        to_side_effect_expr_function_call(expr).function();
      if(function.id() != ID_symbol)
        return &expr;
      const irep_idt &callee = to_symbol_expr(function).get_identifier();
      // the compiler built-ins are evaluated by GCC and Clang in constant
      // expressions (`__builtin_strlen("ab")')
      if(
        !constexpr_callee(callee) &&
        !has_prefix(id2string(callee), "__builtin_"))
      {
        return &expr;
      }
      for(const auto &argument :
          to_side_effect_expr_function_call(expr).arguments())
      {
        if(const exprt *culprit = recurse(argument))
          return culprit;
      }
      return nullptr;
    }
    if(
      statement == ID_assign || statement == ID_assign_plus ||
      statement == ID_assign_minus || statement == ID_assign_mult ||
      statement == ID_assign_div || statement == ID_preincrement ||
      statement == ID_predecrement || statement == ID_postincrement ||
      statement == ID_postdecrement || statement == ID_cpp_new ||
      statement == ID_cpp_new_array || statement == ID_allocate ||
      statement == ID_nondet)
    {
      return &expr;
    }
  }
  for(const auto &op : expr.operands())
  {
    if(const exprt *culprit = recurse(op))
      return culprit;
  }
  return nullptr;
}

void cpp_typecheckt::check_constinit_initializer(symbolt &symbol)
{
  // N5008 [dcl.constinit]/2: "If a variable declared with the constinit
  // specifier has dynamic initialization ([basic.start.dynamic]), the
  // program is ill-formed".  A variable without an initializer is
  // zero-initialized ([basic.start.static]/2); a constructor call is not
  // checked here.
  if(symbol.value.is_nil() || symbol.value.id() == ID_code)
    return;

  // [basic.start.static]/2: constant initialization is static
  // initialization, which precedes all dynamic initialization -- also that
  // of the const variables the initializer reads (`const int k = 3;
  // constinit int b = k + 1;'): fold the value to the constant it is
  // ([expr.const]/28.5: the initializer is manifestly constant-evaluated)
  exprt folded = symbol.value;
  propagate_constants(folded, symbol_table);
  simplify(folded, *this);
  if(is_static_constant_initializer(folded))
  {
    symbol.value = std::move(folded);
    return;
  }

  const exprt value = simplify_expr(symbol.value, *this);
  const exprt *culprit = non_constant_subexpression(
    value,
    symbol_table,
    [this](const irep_idt &id) { return constexpr_objects.count(id) != 0; },
    [this](const irep_idt &id)
    { return is_constexpr_function(id) || lambda_functions.count(id) != 0; });
  if(culprit != nullptr)
  {
    error().source_location = symbol.location;
    error() << "constinit variable '" << symbol.base_name
            << "' does not have a constant initializer: '"
            << to_string(*culprit) << "' is not a constant expression" << eom;
    throw 0;
  }
}

void cpp_typecheckt::convert_initializer(symbolt &symbol)
{
  const irep_idt sym_id = symbol.name;
  // this is needed for template arguments that are types

  if(symbol.is_type)
  {
    if(symbol.value.is_nil())
      return;

    if(symbol.value.id() != ID_type)
    {
      error().source_location = symbol.location;
      error() << "expected type as initializer for '" << symbol.base_name << "'"
              << eom;
      throw 0;
    }

    typecheck_type(symbol.value.type());

    return;
  }

  // do we have an initializer?
  if(symbol.value.is_nil())
  {
    // do we need one?
    if(is_reference(symbol.type))
    {
      error().source_location = symbol.location;
      error() << "'" << symbol.base_name
              << "' is declared as reference but is not initialized" << eom;
      throw 0;
    }

    // C++20: lambda in unevaluated context (decltype).
    // The type carries the lambda function address so that
    // default-initialization produces a valid function pointer.
    const irept &lambda_init = symbol.type.find("#lambda_initializer");
    if(lambda_init.is_not_nil())
    {
      symbol.value = static_cast<const exprt &>(lambda_init);
      return;
    }

    // done
    return;
  }

  // we do have an initializer

  // A catch variable ([except.handle]): its value is supplied by the exception
  // object at runtime, so nondet-initialize it here without synthesising a
  // constructor.  This is marked #exception_catch_init by typecheck_try_catch;
  // handling it uniformly (for scalar and class catch variables alike) avoids
  // trying to construct a class-typed catch variable from the int placeholder.
  if(symbol.value.get_bool("#exception_catch_init"))
  {
    side_effect_expr_nondett nondet{symbol.type, symbol.location};
    // Mark the placeholder so the goto-level exception-lowering pass
    // (remove_cpp_exceptions) can rewrite it to read the thrown value.
    nondet.set("#exception_catch_init", true);
    symbol.value = std::move(nondet);
    return;
  }

  // [expr.const]: the initializer of a constexpr (or constinit) variable -- and
  // of a const variable usable in constant expressions -- is manifestly
  // constant-evaluated, so __builtin_is_constant_evaluated() is true within it
  // ([meta.const.eval]/1).  Constexpr variables are flagged is_macro by the
  // declarator converter (constexpr storage), constinit ones are recorded in
  // constinit_variables; mark the context accordingly while the initializer
  // is type-checked.
  // A constexpr ARRAY or class object is not a macro but its initializer is
  // manifestly constant-evaluated all the same ([dcl.constexpr]/6): `constexpr
  // _CCC __type_kinds[] = {_StrongOrd, __type_to_enum<_Ts>()...}' (libc++'s
  // __get_comp_type) must fold the constexpr calls to constants, so the array
  // is usable in constant expressions ([expr.const]/9).
  std::optional<constant_expression_contextt> constexpr_init_guard;
  if(
    (symbol.is_macro || constexpr_objects.count(symbol.name) != 0 ||
     constinit_variables.count(symbol.name) != 0) &&
    !symbol.is_type)
  {
    constexpr_init_guard.emplace(*this);
  }

  // Ensure a class type is fully elaborated before we decide how to
  // initialize it.  In particular cpp_is_pod (used just below to choose
  // between aggregate initialization and constructor invocation) inspects
  // the class's members for user-provided constructors/destructors; a
  // lazily-instantiated class template specialization (e.g.
  // std::__allocated_ptr<A> used inside std::list's _M_create_node) may not
  // yet have those members populated, which would misclassify it as a POD
  // and wrongly route a braced-init-list to member-wise aggregate
  // initialization instead of a constructor call ([dcl.init.list]/3).
  if(symbol.type.id() == ID_struct_tag)
    elaborate_class_template(symbol.type);

  if(is_reference(symbol.type))
  {
    // read before type-checking rebuilds the node (see decltype_of)
    const bool parenthesized = symbol.value.get_bool(ID_C_parenthesized);
    typecheck_expr(symbol.value);

    if(has_auto(symbol.type))
    {
      // N5008 [dcl.type.auto.deduct]/2.2, /3: `auto &r = e', `const auto &',
      // `auto &&' (a forwarding reference, [temp.deduct.call]/3)
      // C++17: auto x{v} deduces to decltype(v) ([dcl.type.auto.deduct]/2.2.2)
      if(
        symbol.value.id() == ID_initializer_list &&
        symbol.value.operands().size() == 1)
      {
        symbol.value = symbol.value.operands().front();
      }
      symbol.type =
        deduce_placeholder_type(symbol.type, symbol.value, parenthesized);
      if(!is_reference(symbol.type) && !is_rvalue_reference(symbol.type))
      {
        // `decltype(auto)' declared through a reference is ill-formed
        // ([dcl.type.auto.deduct]/4: T shall be the placeholder alone); a
        // deduction that yields a non-reference cannot be bound
        implicit_typecast(symbol.value, symbol.type);
        return;
      }
    }

    reference_initializer(symbol.value, to_reference_type(symbol.type));
  }
  else if(has_auto(symbol.type) && !is_reference(symbol.type))
  {
    // auto type deduction for non-reference types
    // N5008 [dcl.type.auto.deduct]/2.2.2: for `auto x{e}' (a braced-init-list
    // that is not preceded by `=') E is the single element e, and T is
    // deduced from it as for `auto x = e'
    if(
      symbol.value.id() == ID_initializer_list &&
      symbol.value.operands().size() == 1 &&
      symbol.value.get_bool(ID_C_direct_list_init))
    {
      exprt element = to_unary_expr(symbol.value).op();
      symbol.value = std::move(element);
    }
    // C++11: auto x = {1, 2, 3} deduces std::initializer_list<int>
    // ([dcl.type.auto.deduct]/3: copy-list-initialization)
    if(
      symbol.value.id() == ID_initializer_list &&
      !symbol.value.operands().empty())
    {
      if(deduce_initializer_list_placeholder(sym_id))
        return;

      // No std::initializer_list is declared (the program is ill-formed,
      // [dcl.type.auto.deduct]/4); model the list as an array.
      // Type-check the first element to determine T
      exprt first = symbol.value.operands()[0];
      typecheck_expr(first);
      // Build std::initializer_list<T> type
      // For verification purposes, model as a const array
      symbol.type = array_typet(
        first.type(),
        from_integer(symbol.value.operands().size(), size_type()));
      // Type-check all elements
      exprt::operandst elems;
      for(auto &op : symbol.value.operands())
      {
        typecheck_expr(op);
        implicit_typecast(op, first.type());
        elems.push_back(op);
      }
      symbol.value = array_exprt(std::move(elems), to_array_type(symbol.type));
      return;
    }
    // read before type-checking rebuilds the node (see decltype_of)
    const bool parenthesized = symbol.value.get_bool(ID_C_parenthesized);
    // N5008 [over.over]/1.1: a name of an overload set initializing a
    // pointer to function is resolved against the target type -- `int
    // (*g)(int) = pick;' with two overloads of pick did not uniquely resolve
    const typet target_type = symbol.type;
    typecheck_expr(symbol.value, target_typet{target_type});

    // C++17: auto x{v} deduces to decltype(v) ([dcl.type.auto.deduct]/2.2.2)
    if(
      symbol.value.id() == ID_initializer_list &&
      symbol.value.operands().size() == 1)
    {
      symbol.value = symbol.value.operands().front();
    }

    // N5008 [dcl.type.auto.deduct]/2.2, /3-4: `auto', `auto *',
    // `const auto', `decltype(auto)' -- the latter may deduce a reference
    // (`decltype(auto) x = (i)', `decltype(auto) x = f()' with f returning
    // T&&), in which case the variable IS a reference and is bound as one.
    symbol.type =
      deduce_placeholder_type(symbol.type, symbol.value, parenthesized);
    if(is_reference(symbol.type) || is_rvalue_reference(symbol.type))
    {
      reference_initializer(symbol.value, to_reference_type(symbol.type));
      return;
    }

    // N5008 [dcl.constexpr]/6: a constexpr variable whose deduced type is
    // an array or a class is an object, as cpp_declarator_convertert makes
    // one declared with that type: `inline constexpr auto take = __fn{};'
    // (libc++'s customization point objects) stayed a named constant
    // (is_macro) whose uses were folded to the value.  One declared outside
    // a function has static storage duration ([basic.stc.static]/1).
    if(
      symbol.is_macro && !symbol.is_type &&
      (symbol.type.id() == ID_array || symbol.type.id() == ID_struct_tag ||
       symbol.type.id() == ID_union_tag))
    {
      symbol.is_macro = false;
      constexpr_objects.insert(symbol.name);
      if(symbol.type.id() == ID_array)
        to_array_type(symbol.type).element_type().set(ID_C_constant, true);
      else
        symbol.type.set(ID_C_constant, true);
      if(symbol.location.get_function().empty())
      {
        symbol.is_static_lifetime = true;
        symbol.is_thread_local = false;
        // initialized as declarator-declared static objects are
        // ([basic.start.static], [basic.start.dynamic])
        dynamic_initializations.push_back(symbol.name);
      }
    }

    // the type deduced for `auto' is never a reference ([expr.type]/1): the
    // front end represents a reference-typed expression as a marked
    // pointer; read the referent before initializing the object
    add_implicit_dereference(symbol.value);
    if(symbol.type.id() != ID_struct_tag || cpp_is_pod(symbol.type))
      implicit_typecast(symbol.value, symbol.type);

    // N5008 [dcl.init.general]/16.6.2 + [class.copy.elision]: when the deduced
    // type is a non-POD class, the destination is initialized by the
    // copy/move CONSTRUCTOR chosen by overload resolution (a prvalue of the
    // class type initializes the object directly) -- not by a bitwise
    // assignment.  Leaving the raw initializer here made goto conversion
    // ASSIGN bitwise and then run the source's DESTRUCTOR where the source
    // is a temporary: `auto m = std::map<...>{...}` freed the tree nodes
    // m's copied pointers still referenced, `auto g = make_guard()` (a
    // function-call prvalue -- libstdc++ 16's
    // `auto __guard = std::__allocate_guarded_obj(__alloc)` in
    // std::list::_M_create_node) freed the node just allocated, and
    // `auto b = a;` shared a's resources with b, which both destructors
    // then released.  Routing through cpp_constructor selects the copy or
    // move constructor as for an explicitly typed declaration.
    if(symbol.type.id() == ID_struct_tag && !cpp_is_pod(symbol.type))
    {
      symbol_exprt destination(symbol.name, symbol.type);
      destination.set(ID_C_lvalue, true);
      already_typechecked_exprt::make_already_typechecked(destination);
      exprt::operandst ops;
      ops.push_back(symbol.value);
      already_typechecked_exprt::make_already_typechecked(ops.back());
      auto constructor =
        cpp_constructor(symbol.value.source_location(), destination, ops);
      if(constructor.has_value())
        symbol.value = constructor.value();
    }
  }
  else if(cpp_is_pod(symbol.type))
  {
    if(
      symbol.type.id() == ID_pointer &&
      to_pointer_type(symbol.type).base_type().id() == ID_code &&
      symbol.value.id() == ID_address_of &&
      to_address_of_expr(symbol.value).object().id() == ID_cpp_name)
    {
      // initialization of a function pointer with
      // the address of a function: use pointer type information
      // for the sake of overload resolution

      cpp_typecheck_fargst fargs;
      fargs.in_use = true;

      const code_typet &code_type =
        to_code_type(to_pointer_type(symbol.type).base_type());

      for(const auto &parameter : code_type.parameters())
      {
        exprt new_object(ID_new_object, parameter.type());
        new_object.set(ID_C_lvalue, true);

        if(parameter.get_this())
        {
          fargs.has_object = true;
          new_object.type() = to_pointer_type(parameter.type()).base_type();
        }

        fargs.operands.push_back(new_object);
      }

      exprt resolved_expr = resolve(
        to_cpp_name(
          static_cast<irept &>(to_address_of_expr(symbol.value).object())),
        cpp_typecheck_resolvet::wantt::BOTH,
        fargs);

      // For pointer-to-member-function, the symbol type includes a
      // to_member attribute and the resolved expression may have a
      // different representation. Skip the strict type check when
      // pointer-to-member is involved.
      if(
        symbol.type.find(ID_to_member).is_nil() &&
        to_pointer_type(symbol.type).base_type() != resolved_expr.type())
      {
        DATA_INVARIANT_WITH_DIAGNOSTICS(
          false,
          "symbol type must match",
          symbol.type.pretty(),
          resolved_expr.type().pretty(),
          symbol.location);
      }

      if(resolved_expr.id() == ID_symbol)
      {
        symbol.value = address_of_exprt(resolved_expr);

        if(symbol.type.find(ID_to_member).is_not_nil())
        {
          symbol.value.type().add(ID_to_member) =
            symbol.type.find(ID_to_member);
          set_member_function_pointer_width(symbol.value.type());
        }
      }
      else if(resolved_expr.id() == ID_member)
      {
        const symbolt &function_symbol =
          lookup(resolved_expr.get(ID_component_name));
        // a pointer to a VIRTUAL member function designates the thunk that
        // dispatches through the virtual table ([expr.call]/2, as in
        // typecheck_expr_address_of)
        if(function_symbol.type.get_bool(ID_C_is_virtual))
        {
          symbol.value = address_of_exprt(
            virtual_dispatch_thunk(function_symbol.name).symbol_expr());
        }
        else
          symbol.value = address_of_exprt(function_symbol.symbol_expr());

        // N5008 [expr.unary.op]/3.1: the pointer to member is one of the
        // class m is a member of -- the class declaring the function, whose
        // object its `this' points to -- which for a function inherited
        // from a base B is B, not the class of the target type
        // (libstdc++'s __str_codecvt_in: `_ConvFn __fn =
        // &codecvt<_CharT, char, _State>::in;' with `in' a member of
        // __codecvt_abstract_base).  [conv.mem]/2 then converts it.
        typet member_class = to_member_expr(resolved_expr).compound().type();
        const auto &parameters =
          to_code_type(function_symbol.type).parameters();
        if(
          !parameters.empty() && parameters.front().get_this() &&
          parameters.front().type().id() == ID_pointer &&
          to_pointer_type(parameters.front().type()).base_type().id() ==
            ID_struct_tag)
        {
          member_class = to_pointer_type(parameters.front().type()).base_type();
        }
        member_class.remove(ID_C_constant);
        member_class.remove(ID_C_volatile);
        symbol.value.type().add(ID_to_member) = member_class;
        set_member_function_pointer_width(symbol.value.type());

        exprt converted;
        if(
          symbol.type != symbol.value.type() &&
          standard_conversion_pointer_to_member(
            symbol.value, symbol.type, converted))
        {
          symbol.value = converted;
        }
      }
      else
        UNREACHABLE;

      if(symbol.type != symbol.value.type())
      {
        error().source_location = symbol.location;
        error() << "conversion from '" << to_string(symbol.value.type())
                << "' to '" << to_string(symbol.type) << "' " << eom;
        throw 0;
      }

      return;
    }

    {
      exprt val = symbol.value;
      try
      {
        // [over.over]/1.1, as above
        const typet target_type = symbol.type;
        typecheck_expr(val, target_typet{target_type});
      }
      catch(...)
      {
        // Type-check of the initializer failed.  This is most often
        // a variable template whose body references an unmodeled
        // libstdc++ helper — for example,
        // `is_trivially_destructible_v<T>`'s body
        // `is_trivially_destructible<T>::value` reaches
        // `__is_destructible_safe<T>` whose
        // `decltype(declval<_Tp&>().~_Tp())` SFINAE chain CBMC's
        // type-checker can't always fully evaluate.
        //
        // Leaving `symbol.value` as the partially-converted cpp_name
        // would corrupt every use of the variable template: the use
        // site in `cpp_typecheck_resolvet::resolve` copies
        // `symbol.value` directly into the resolved expression when
        // `symbol.is_macro` is set (variable templates declared
        // `inline constexpr` are macros in CBMC's representation).
        // A cpp_name with no type then surfaces downstream as
        //   `invalid implicit conversion from '<<type:>>' to 'bool'`.
        //
        // Reset the value to nil so the use site falls back to the
        // `symbol_exprt(name, type)` branch instead of inlining the
        // broken cpp_name.  This is a soft SFINAE-style failure: the
        // symbol still exists with its declared type, but its value
        // is opaque, and downstream uses get a typed symbol_expr.
        symbolt &symbol_w = symbol_table.get_writeable_ref(sym_id);
        symbol_w.value.make_nil();
        throw;
      }
      symbolt &symbol = symbol_table.get_writeable_ref(sym_id);
      symbol.value = std::move(val);
    }

    // a constant-initialized variable's value (see
    // discard_constant_comma_operands)
    if(constexpr_init_guard.has_value())
      discard_constant_comma_operands(symbol.value);

    // the class of a pointer-to-member initializer completes a declared type
    // without one (`auto'); a declared `int B::*' keeps its class, the value
    // is converted to it ([conv.mem]/2)
    if(
      symbol.value.type().find(ID_to_member).is_not_nil() &&
      symbol.type.find(ID_to_member).is_nil())
    {
      symbol.type.add(ID_to_member) = symbol.value.type().find(ID_to_member);
      set_member_function_pointer_width(symbol.type);
    }

    // N5008 [dcl.init.string]/1: an array of character type may be
    // initialized by a string literal of the matching kind.  A narrow
    // literal is a string_constant; a wide/UTF literal (`L"de"', u"...",
    // U"...") is already an array expression flagged as a string constant,
    // and needs the same array initialization (element type adjustment,
    // bound from the literal for `const wchar_t w[] = L"de"') -- the
    // generic conversion below rejected it ("invalid implicit conversion
    // from 'int [3l]' to 'const int []'").
    // N5008 [dcl.init.list]/3.8: `E e{v};' for an enumeration E with a
    // fixed underlying type
    if(
      symbol.value.id() == ID_initializer_list &&
      symbol.value.operands().size() == 1 &&
      symbol.value.get_bool(ID_C_direct_list_init))
    {
      exprt element = to_unary_expr(symbol.value).op();
      if(list_initialize_fixed_enum(element, symbol.type))
        symbol.value = std::move(element);
    }
    if(
      symbol.value.id() == ID_initializer_list ||
      symbol.value.id() == ID_string_constant ||
      (symbol.value.id() == ID_array &&
       symbol.value.get_bool(ID_C_string_constant) &&
       symbol.type.id() == ID_array))
    {
      do_initializer(symbol.value, symbol.type, true);

      if(symbol.type.find(ID_size).is_nil())
        symbol.type = symbol.value.type();
    }
    else if(has_auto(symbol.type))
    {
      cpp_convert_auto(symbol.type, symbol.value.type(), get_message_handler());
      typecheck_type(symbol.type);
      implicit_typecast(symbol.value, symbol.type);
    }
    else
      implicit_typecast(symbol.value, symbol.type);

#if 0
    simplify_exprt simplify(*this);
    exprt tmp_value = symbol.value;
    if(!simplify.simplify(tmp_value))
      symbol.value.swap(tmp_value);
#endif
  }
  else
  {
    // we need a constructor
    // Re-acquire symbol reference — earlier type-checking may have
    // invalidated it through symbol table reallocation.
    symbolt &symbol = symbol_table.get_writeable_ref(sym_id);

    // N5008 [dcl.init.list]/5: initializing a std::initializer_list<E> object
    // itself from a braced-init-list is special -- a backing const E[N] array
    // is synthesised and the object refers to it.  This is NOT the general
    // class init-list-constructor path below: initializer_list's own
    // constructors are copy/default/(const E*, size_t) internal, so that path
    // would (wrongly) try to match the elements against them and report
    // "found no match".  Handle it directly.
    if(
      symbol.value.id() == ID_initializer_list &&
      symbol.type.id() == ID_struct_tag &&
      id2string(to_struct_tag_type(symbol.type).get_identifier())
          .find("tag-initializer_list<") != std::string::npos)
    {
      auto il_val = build_initializer_list_value(
        to_struct_tag_type(symbol.type), symbol.value);
      if(il_val.has_value())
      {
        symbol.value = std::move(*il_val);
        return;
      }
    }

    // Aggregate initialization: for braced-init-list on non-POD struct
    // types that have no user-declared constructors (only compiler-
    // generated copy/move constructors), perform member-by-member
    // initialization.  This handles non-POD aggregates such as structs
    // with reference members.
    if(
      symbol.value.id() == ID_initializer_list &&
      symbol.type.id() == ID_struct_tag)
    {
      const struct_typet &struct_type =
        follow_tag(to_struct_tag_type(symbol.type));

      // Find initializer_list<T> constructor AND check for non-copy
      // constructors in ONE pass, before any operation that might
      // invalidate the struct reference through template elaboration.
      // N5008 [dcl.init.aggr]/1: a user-declared constructor TEMPLATE (e.g.
      // ref_view's `template<__different_from<ref_view> _Tp> ref_view(_Tp&&)`)
      // or an inherited constructor also makes the class a non-aggregate;
      // neither is a component of the struct, the type carries flags instead
      // (as cpp_constructor's aggregate check reads them).
      bool has_non_copy_ctor =
        struct_type.get_bool("has_template_constructor") ||
        struct_type.get_bool("has_inherited_constructor");
      irep_idt il_tag_id;
      for(const auto &c : struct_type.components())
      {
        if(c.type().id() != ID_code || c.get_bool(ID_from_base))
          continue;
        const code_typet &code_type = to_code_type(c.type());
        if(code_type.return_type().id() != ID_constructor)
          continue;
        const auto &params = code_type.parameters();
        if(params.size() <= 1)
          continue;
        // A copy/move constructor's sole parameter is a reference to the
        // class's own type ([class.copy.ctor]/1-2).  Such a constructor does
        // not, by itself, make the class a non-aggregate for member-wise
        // initialization.  A two-parameter constructor whose parameter is a
        // reference to some *other* type (e.g. a converting constructor
        // `Wrap(int&)`) is a genuine user-provided constructor and must
        // disable aggregate initialization.
        if(params.size() == 2 && is_reference(params[1].type()))
        {
          const typet &referent = to_pointer_type(params[1].type()).base_type();
          if(
            referent.id() == ID_struct_tag &&
            symbol.type.id() == ID_struct_tag &&
            to_struct_tag_type(referent).get_identifier() ==
              to_struct_tag_type(symbol.type).get_identifier())
            continue;
        }
        has_non_copy_ctor = true;
        // Check first non-this param for initializer_list<T>
        if(il_tag_id.empty())
        {
          for(const auto &p : params)
          {
            if(p.get_this())
              continue;
            typet pt = p.type();
            if(is_reference(pt))
              pt = to_pointer_type(pt).base_type();
            if(
              pt.id() == ID_struct_tag &&
              id2string(to_struct_tag_type(pt).get_identifier())
                  .find("tag-initializer_list<") != std::string::npos)
            {
              il_tag_id = to_struct_tag_type(pt).get_identifier();
            }
            break;
          }
        }
        if(!il_tag_id.empty())
          break;
      }

      // Brace-init-list to std::initializer_list<T> constructor.  Only
      // when this initializer-list constructor is viable for the list
      // ([over.match.list]/1 phase 1.1): otherwise fall through so the
      // elements become the constructor arguments (phase 1.2).  Attempting
      // it when non-viable would emit a spurious element-conversion error
      // (e.g. const char* -> char for `std::string s{p}`).
      if(
        !il_tag_id.empty() &&
        has_viable_init_list_constructor(symbol.type, symbol.value))
      {
        // Re-acquire symbol — the loop may have invalidated it.
        symbolt &symbol = symbol_table.get_writeable_ref(sym_id);
        auto il_val = build_init_list_argument(symbol.type, symbol.value);
        if(il_val.has_value())
        {
          symbol_exprt expr_sym(symbol.name, symbol.type);
          expr_sym.set(ID_C_lvalue, true);
          already_typechecked_exprt::make_already_typechecked(expr_sym);
          exprt::operandst ctor_ops;
          already_typechecked_exprt::make_already_typechecked(*il_val);
          ctor_ops.push_back(std::move(*il_val));
          auto ctor =
            cpp_constructor(symbol.value.source_location(), expr_sym, ctor_ops);
          if(ctor.has_value())
          {
            symbol.value = ctor.value();
            return;
          }
        }
      }

      if(!has_non_copy_ctor)
      {
        const auto &ops = symbol.value.operands();
        std::size_t idx = 0;
        bool aggregate = true;

        // C++17: check if we have base class initializers
        bool has_base_init = struct_type.id() == ID_struct &&
                             !to_struct_type(struct_type).bases().empty();

        // N5008 [dcl.init.aggr]/4.3: each element is copy-initialized
        // from its initializer-clause -- an element of a class type with a
        // non-trivial copy constructor or destructor by that class's
        // constructor ([dcl.init.general]/16.6), not by copying the bits
        // of a temporary that is then destroyed (`P p{"ab", 1}' with a
        // std::string member freed the buffer p.name kept pointing to).
        if(!has_base_init && has_non_pod_class_member(struct_type))
        {
          symbol_exprt object{symbol.name, symbol.type};
          object.set(ID_C_lvalue, true);
          // copies: initializing may modify the symbol table
          const exprt::operandst ops_copy = symbol.value.operands();
          const struct_typet struct_copy = to_struct_type(struct_type);
          const source_locationt location = symbol.value.source_location();
          code_blockt block;
          aggregate_member_initialization(
            object, struct_copy, ops_copy, location, block);
          symbol_table.get_writeable_ref(sym_id).value = std::move(block);
          return;
        }

        if(has_base_init)
        {
          // Convert to constructor-style code that initializes
          // base subobjects and members individually.
          // Copy operands since cpp_constructor may modify symbol.value.
          exprt::operandst ops_copy = symbol.value.operands();
          // N5008 [dcl.init.aggr]/5: with an empty list every element is
          // initialized from its default member initializer or
          // value-initialized -- the value-initialization of the empty list
          // (zero, then the implicit default constructor's NSDMIs), not the
          // default-initialization of no operands
          if(ops_copy.empty())
            ops_copy.push_back(symbol.value);
          symbol_exprt sym_expr(symbol.name, symbol.type);
          sym_expr.set(ID_C_lvalue, true);
          already_typechecked_exprt::make_already_typechecked(sym_expr);
          auto init =
            cpp_constructor(symbol.value.source_location(), sym_expr, ops_copy);
          if(init.has_value())
          {
            symbol.value = std::move(*init);
            return;
          }
        }

        // all-zero start so that the layout's padding components are present
        auto result_opt = zero_struct_value(symbol.type, symbol.location);
        struct_exprt result =
          result_opt.has_value() ? *result_opt : struct_exprt({}, symbol.type);
        aggregate = aggregate && result_opt.has_value();
        for(const auto &c : struct_type.components())
        {
          if(!aggregate)
            break;
          // [class.bit]/1, [class.mem]: padding inserted for ABI layout is not
          // a member; aggregate initialisation matches initialiser-clauses to
          // members positionally, so a padding component must not consume one.
          if(
            c.get_bool(ID_from_base) || c.get_bool(ID_is_type) ||
            c.get_bool(ID_is_static) || c.get_is_padding() ||
            c.type().id() == ID_code)
          {
            continue;
          }
          if(idx < ops.size())
          {
            exprt val = ops[idx++];
            typecheck_expr(val);
            if(is_reference(c.type()))
              reference_initializer(val, to_reference_type(c.type()));
            else
              implicit_typecast(val, c.type());
            set_struct_member_value(result, struct_type, c, std::move(val));
          }
          else
          {
            aggregate = false;
            break;
          }
        }
        if(aggregate)
        {
          symbol.value = std::move(result);
          return;
        }
      }
    }

    // Complete the bound of an array of unknown bound from its brace-enclosed
    // initializer ([dcl.array]/7, [dcl.init.aggr]/10) before constructing it,
    // so the symbol has a complete type (e.g. for sizeof) and per-element
    // construction below has a definite element count.  (Scalar/POD element
    // types are handled on the POD initializer path above.)
    if(
      symbol.type.id() == ID_array &&
      to_array_type(symbol.type).size().is_nil() &&
      symbol.value.id() == ID_initializer_list)
    {
      to_array_type(symbol.type).size() =
        from_integer(symbol.value.operands().size(), size_type());
    }

    symbol_exprt expr_symbol(symbol.name, symbol.type);
    expr_symbol.set(ID_C_lvalue, true);
    already_typechecked_exprt::make_already_typechecked(expr_symbol);

    exprt::operandst ops;

    // For braced-init-list, first try passing as a single
    // std::initializer_list argument (C++11 [over.match.list]).
    // If that fails, fall back to unpacking the elements as
    // individual constructor arguments.
    if(
      symbol.value.id() == ID_initializer_list &&
      symbol.value.operands().empty() &&
      (symbol.type.id() == ID_struct_tag || symbol.type.id() == ID_union_tag))
    {
      // N5008 [dcl.init.list]/3.5, [over.match.list]/1: an EMPTY
      // braced-init-list for a class with a default constructor
      // value-initializes the object (no initializer-list constructor is
      // considered).  Hand the empty list to cpp_constructor as such: it
      // zero-initializes before running a default constructor that is not
      // user-provided ([dcl.init.general]/9.1), which unpacking the list
      // into zero arguments -- plain default-initialization -- did not.
      ops.push_back(symbol.value);
    }
    else if(symbol.value.id() == ID_initializer_list)
    {
      // Per [over.match.list]/1: use an initializer-list constructor with
      // the braced-init-list as a single argument (phase 1.1) only if one
      // is viable; otherwise use the elements of the list as the
      // constructor arguments (phase 1.2).  Attempting a non-viable
      // initializer-list constructor would emit a spurious conversion
      // error (e.g. const char* -> char for `std::string s{p}`).
      if(has_viable_init_list_constructor(symbol.type, symbol.value))
      {
        ops.push_back(symbol.value);
        try
        {
          auto constructor =
            cpp_constructor(symbol.value.source_location(), expr_symbol, ops);
          if(constructor.has_value())
          {
            symbol.value = constructor.value();
            return;
          }
        }
        catch(...)
        {
          // initializer_list constructor not found — fall through
        }
        // Fall back to unpacking
        ops = symbol.value.operands();
      }
      else
        ops = symbol.value.operands();
      // N5008 [over.best.ics.general]/4.5: in this second phase, when the
      // list's only element is itself a braced-init-list, a constructor's first
      // parameter of type X or reference to cv X (the copy and move
      // constructors) is not reached by a user-defined conversion -- `conj
      // c{{1, 2, 3, 4}}' selects conj(vec), not the copy constructor from a
      // conj built by conj(int, int, int, int) (CBMC's own
      // instrument_spec_assigns.cpp, `and_exprt{{a, b, c, d}}', dog-fooding)
      if(
        ops.size() == 1 && ops.front().id() == ID_initializer_list &&
        symbol.type.id() == ID_struct_tag)
      {
        ops.front().set(
          ID_C_no_user_defined_conversion_to,
          to_struct_tag_type(symbol.type).get_identifier());
      }
    }
    else
    {
      // N5008 [dcl.init.general]/16.6.3: copy-initialization `T x = e' with
      // e of another type converts e to T by a user-defined conversion
      // sequence; [over.match.copy]/1.1: only the CONVERTING (non-explicit)
      // constructors of T are candidates ([class.conv.ctor]/2).  Constructor
      // overload resolution below would also consider explicit ones: reject
      // the initialization when only an explicit constructor accepts e, and
      // use the converting constructor otherwise.
      bool has_explicit_constructor = false;
      if(symbol.type.id() == ID_struct_tag)
      {
        for(const auto &c :
            follow_tag(to_struct_tag_type(symbol.type)).components())
        {
          if(
            c.get_bool(ID_is_explicit) && c.type().id() == ID_code &&
            to_code_type(c.type()).return_type().id() == ID_constructor)
          {
            has_explicit_constructor = true;
          }
        }
      }
      exprt value = symbol.value;
      if(has_explicit_constructor)
        typecheck_expr(value);
      typet value_type =
        has_explicit_constructor ? value.type() : typet{ID_nil};
      if(is_reference(value_type))
        value_type = to_reference_type(value_type).base_type();
      // Only for a NON-CLASS e: probing the explicit constructors with a
      // class-type e would consider e's conversion functions, and so
      // instantiate conversion function templates for their parameter
      // types, which [over.match.copy]/1.1 never does (`std::vector<int> x =
      // r;' with `template <class C> operator C()' and the explicit
      // vector(const allocator_type &)).
      if(
        has_explicit_constructor && value_type.id() != ID_empty &&
        value_type.is_not_nil() && value_type.id() != ID_struct_tag &&
        value_type.id() != ID_union_tag)
      {
        const auto explicit_ctors = viable_one_argument_constructors(
          to_struct_tag_type(symbol.type), value);
        if(explicit_ctors != explicit_constructorst::NONE_VIABLE)
        {
          exprt converted;
          unsigned rank = 0;
          bool convertible = false;
          {
            sfinae_contextt probe{*this};
            try
            {
              convertible = implicit_conversion_sequence(
                value, symbol.type, converted, rank);
            }
            catch(...)
            {
              convertible = false;
            }
          }
          if(
            !convertible &&
            explicit_ctors == explicit_constructorst::ONLY_EXPLICIT)
          {
            error().source_location = symbol.value.source_location();
            error() << "copy-initialization of '" << to_string(symbol.type)
                    << "' from '" << to_string(value.type())
                    << "' requires an explicit constructor" << eom;
            throw 0;
          }
          // the converting constructor chosen by [over.match.copy] then
          // initializes the object (the copy/move of the temporary being
          // elided, [dcl.init.general]/16.6.1); constructor resolution below
          // would prefer an explicit E(int) over a converting E(long)
          if(
            convertible && converted.id() == ID_side_effect &&
            converted.get(ID_statement) == ID_temporary_object)
          {
            symbol.value = converted;
            return;
          }
        }
      }
      ops.push_back(symbol.value);
    }

    auto constructor =
      cpp_constructor(symbol.value.source_location(), expr_symbol, ops);

    if(constructor.has_value())
      symbol.value = constructor.value();
    else
      symbol.value = nil_exprt();
  }
}

void cpp_typecheckt::zero_initializer(
  const exprt &object,
  const typet &type,
  const source_locationt &source_location,
  exprt::operandst &ops)
{
  if(type.id() == ID_struct_tag)
  {
    const auto &struct_type = follow_tag(to_struct_tag_type(type));

    if(struct_type.is_incomplete())
    {
      error().source_location = source_location;
      error() << "cannot zero-initialize incomplete struct" << eom;
      throw 0;
    }

    for(const auto &component : struct_type.components())
    {
      if(component.type().id() == ID_code)
        continue;

      if(component.get_bool(ID_is_type))
        continue;

      if(component.get_bool(ID_is_static))
        continue;

      member_exprt member(object, component.get_name(), component.type());

      // recursive call
      zero_initializer(member, component.type(), source_location, ops);
    }
  }
  else if(
    type.id() == ID_array && !cpp_is_pod(to_array_type(type).element_type()))
  {
    const array_typet &array_type = to_array_type(type);
    const exprt &size_expr = array_type.size();

    if(size_expr.id() == ID_infinity)
      return; // don't initialize

    const mp_integer size =
      numeric_cast_v<mp_integer>(to_constant_expr(size_expr));
    CHECK_RETURN(size >= 0);

    exprt::operandst empty_operands;
    for(mp_integer i = 0; i < size; ++i)
    {
      index_exprt index(
        object, from_integer(i, c_index_type()), array_type.element_type());
      zero_initializer(index, array_type.element_type(), source_location, ops);
    }
  }
  else if(type.id() == ID_union_tag)
  {
    const auto &union_type = follow_tag(to_union_tag_type(type));

    if(union_type.is_incomplete())
    {
      error().source_location = source_location;
      error() << "cannot zero-initialize incomplete union" << eom;
      throw 0;
    }

    // Select the largest component for zero-initialization
    mp_integer max_comp_size = 0;

    union_typet::componentt comp;

    for(const auto &component : union_type.components())
    {
      DATA_INVARIANT(component.type().is_not_nil(), "missing component type");

      if(component.type().id() == ID_code)
        continue;

      auto component_size_opt = size_of_expr(component.type(), *this);

      const auto size_int =
        numeric_cast<mp_integer>(component_size_opt.value_or(nil_exprt()));
      if(size_int.has_value())
      {
        if(*size_int > max_comp_size)
        {
          max_comp_size = *size_int;
          comp = component;
        }
      }
    }

    if(max_comp_size > 0)
    {
      const cpp_namet cpp_name(comp.get_base_name(), source_location);

      exprt member(ID_member);
      member.copy_to_operands(object);
      member.set(ID_component_cpp_name, cpp_name);
      zero_initializer(member, comp.type(), source_location, ops);
    }
  }
  else if(type.id() == ID_c_enum_tag)
  {
    const unsignedbv_typet enum_type(
      to_bitvector_type(follow_tag(to_c_enum_tag_type(type)).underlying_type())
        .get_width());

    exprt zero =
      typecast_exprt::conditional_cast(from_integer(0, enum_type), type);
    already_typechecked_exprt::make_already_typechecked(zero);

    code_frontend_assignt assign;
    assign.lhs() = object;
    assign.rhs() = zero;
    assign.add_source_location() = source_location;

    typecheck_expr(assign.lhs());
    assign.lhs().type().set(ID_C_constant, false);
    already_typechecked_exprt::make_already_typechecked(assign.lhs());

    typecheck_code(assign);
    ops.push_back(assign);
  }
  else
  {
    const auto value =
      itanium_abi_cpp_zero_initializer(type, source_location, *this);
    if(!value.has_value())
    {
      error().source_location = source_location;
      error() << "cannot zero-initialize '" << to_string(type) << "'" << eom;
      throw 0;
    }

    code_frontend_assignt assign(object, *value);
    assign.add_source_location() = source_location;

    typecheck_expr(assign.lhs());
    assign.lhs().type().set(ID_C_constant, false);
    already_typechecked_exprt::make_already_typechecked(assign.lhs());

    typecheck_code(assign);
    ops.push_back(assign);
  }
}

bool cpp_typecheckt::list_initialize_fixed_enum(
  exprt &element,
  const typet &target)
{
  // N5008 [dcl.init.list]/3.8: if T is an enumeration with a fixed
  // underlying type, the initializer-list has a single element v of scalar
  // type that can be implicitly converted to the underlying type, and the
  // initialization is direct-list-initialization, the object is
  // initialized with the value T(v); narrowing ([dcl.init.list]/7) is not
  // diagnosed here.
  if(
    target.id() != ID_c_enum_tag || !follow_tag(to_c_enum_tag_type(target))
                                       .get_bool(ID_C_fixed_underlying_type))
  {
    return false;
  }
  exprt value = element.id() == ID_already_typechecked
                  ? to_already_typechecked_expr(element).get_expr()
                  : element;
  if(value.type().is_nil() || value.type().id().empty())
    typecheck_expr(value);
  const typet &t = value.type();
  const bool convertible =
    t.id() == ID_signedbv || t.id() == ID_unsignedbv || t.id() == ID_c_bool ||
    t.id() == ID_bool ||
    (t.id() == ID_c_enum_tag &&
     !follow_tag(to_c_enum_tag_type(t)).get_bool(ID_C_class));
  if(!convertible)
    return false;
  element = already_typechecked_exprt{typecast_exprt{value, target}};
  return true;
}
