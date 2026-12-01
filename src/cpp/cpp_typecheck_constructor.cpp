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
#include <util/std_code.h>
#include <util/symbol_table_base.h>

#include <goto-programs/goto_instruction_code.h>

#include <ansi-c/anonymous_member.h>

#include "cpp_sfinae_context.h"
#include "cpp_typecheck.h"
#include "itanium_abi_cpp_zero_initializer.h"

#include <algorithm>
#include <functional>

bool cpp_typecheckt::class_is_empty(const struct_typet &type)
{
  for(const auto &c : type.components())
  {
    // N5008 [meta.unary.prop]/5: no non-static data members other than
    // subobjects of zero size (an empty potentially-overlapping member, see
    // make_empty_potentially_overlapping_members_zero_sized)
    if(
      c.type().id() != ID_code && !c.get_bool(ID_is_static) &&
      !c.get_bool(ID_is_type) && !c.get_is_padding() &&
      c.find("#nua_type").is_nil() &&
      !(c.type().id() == ID_c_bit_field &&
        to_c_bit_field_type(c.type()).get_width() == 0))
    {
      return false;
    }
  }
  return true;
}

/// Generate code to copy the parent.
/// \param source_location: location for generated code
/// \param parent_type: type of the typechecked parent
/// \param arg_name: name of argument that is being copied
/// \param [out] block: non-typechecked block
/// \param is_move: generate a move rather than a copy
/// \param parent_is_empty: the parent is an empty class (nothing to copy)
static void copy_parent(
  const source_locationt &source_location,
  const typet &parent_type,
  const irep_idt &arg_name,
  exprt &block,
  bool is_move = false,
  bool parent_is_empty = false)
{
  // An EMPTY base subobject has zero size ([intro.object]/8: only a complete
  // object of empty class type has its one byte) -- there is nothing to
  // copy.  The base's one-byte complete-object layout (`$empty') must not
  // be assigned through a pointer into the derived object: that byte is
  // the first byte of whatever the derived class stores there (libstdc++'s
  // std::allocator base of _List_impl sits over _M_node._M_next).
  if(parent_is_empty && !is_move)
    return;

  // N5008 [class.copy.assign]/12: each base subobject is identified by
  // its TYPE.  Build the slicing casts from the resolved base type
  // rather than the base's unqualified name: with two bases from the
  // same class template (libstdc++'s _Hashtable_base :
  // _Hashtable_ebo_helper<1,...>, _Hashtable_ebo_helper<0,...>) the
  // unqualified name does not uniquely resolve.
  typet base_t = parent_type;
  base_t.remove(ID_C_base_name);
  exprt op0("explicit-typecast", pointer_type(base_t));
  op0.set(ID_C_direct_base_cast, true);
  op0.copy_to_operands(exprt("cpp-this"));
  op0.add_source_location()=source_location;

  exprt op1("explicit-typecast", pointer_type(base_t));
  op1.set(ID_C_direct_base_cast, true);
  op1.type().set(ID_C_reference, true);
  if(is_move)
    op1.type().set(ID_C_rvalue_reference, true);
  else
    to_pointer_type(op1.type()).base_type().set(ID_C_constant, true);
  op1.get_sub().push_back(cpp_namet(arg_name, source_location));
  op1.add_source_location()=source_location;

  // [class.copy.assign]/12: the implicit move-assignment operator assigns
  // each base from the corresponding subobject of the source cast to an
  // xvalue, *as if by the base's move-assignment operator*, so its side
  // effects run (e.g. libstdc++'s __uniq_ptr_impl::operator=(&&) resets the
  // target and nulls the moved-from pointer).  Use an expression assignment,
  // which overload-resolves to the base's operator=; the copy path keeps the
  // frontend assignment (a direct subobject copy) as before.
  if(is_move)
  {
    side_effect_expr_assignt assign(
      dereference_exprt(op0), op1, typet(), source_location);
    assign.lhs().add_source_location() = source_location;
    code_expressiont code(assign);
    code.add_source_location() = source_location;
    block.operands().push_back(code);
    return;
  }

  code_frontend_assignt code(dereference_exprt(op0), op1);
  code.add_source_location() = source_location;

  block.operands().push_back(code);
}

/// Generate code to copy the member.
/// \param source_location: location for generated code
/// \param member_base_name: name of a member
/// \param arg_name: name of argument that is being copied
/// \param [out] block: non-typechecked block
/// \param is_move: generate a move rather than a copy
/// \param member_type: the member's type, when known
static void copy_member(
  const source_locationt &source_location,
  const irep_idt &member_base_name,
  const irep_idt &arg_name,
  exprt &block,
  bool is_move = false,
  const typet &member_type = typet{})
{
  cpp_namet op0(member_base_name, source_location);

  exprt op1(ID_member);
  op1.add(ID_component_cpp_name, cpp_namet(member_base_name, source_location));
  op1.copy_to_operands(cpp_namet(arg_name, source_location).as_expr());
  op1.add_source_location()=source_location;

  // [class.copy.assign]/12: the implicit move-assignment operator assigns
  // each member from the corresponding member of the source cast to an
  // xvalue, selecting the member's move-assignment operator (for scalars the
  // xvalue simply yields the value, coinciding with a copy).
  if(
    is_move &&
    (member_type.id() == ID_struct_tag || member_type.id() == ID_union_tag))
  {
    reference_typet rref = reference_type(member_type);
    rref.set(ID_C_rvalue_reference, true);
    exprt cast("explicit-typecast", rref);
    cast.add_source_location() = source_location;
    cast.add_to_operands(std::move(op1));
    op1 = std::move(cast);
  }

  side_effect_expr_assignt assign(op0.as_expr(), op1, typet(), source_location);
  assign.lhs().add_source_location() = source_location;

  code_expressiont code(assign);
  code.add_source_location() = source_location;

  block.operands().push_back(code);
}

/// Generate code to copy the member.
/// \param source_location: location for generated code
/// \param member_base_name: name of array member
/// \param i: index to copy
/// \param arg_name: name of argument that is being copied
/// \param [out] block: non-typechecked block
static void copy_array(
  const source_locationt &source_location,
  const irep_idt &member_base_name,
  mp_integer i,
  const irep_idt &arg_name,
  exprt &block)
{
  // Build the index expression
  const exprt constant = from_integer(i, c_index_type());

  const cpp_namet array(member_base_name, source_location);

  exprt member(ID_member);
  member.add(
    ID_component_cpp_name, cpp_namet(member_base_name, source_location));
  member.copy_to_operands(cpp_namet(arg_name, source_location).as_expr());

  side_effect_expr_assignt assign(
    binary_exprt(array.as_expr(), ID_index, constant, typet()),
    binary_exprt(member, ID_index, constant, typet()),
    typet(),
    source_location);

  assign.lhs().add_source_location() = source_location;
  assign.rhs().add_source_location() = source_location;

  code_expressiont code(assign);
  code.add_source_location() = source_location;

  block.operands().push_back(code);
}

/// Generate code for implicit default constructors
void cpp_typecheckt::default_ctor(
  const source_locationt &source_location,
  const irep_idt &base_name,
  cpp_declarationt &ctor) const
{
  cpp_declaratort decl;
  decl.name() = cpp_namet(base_name, source_location);
  decl.type()=typet(ID_function_type);
  decl.type().add_subtype().make_nil();
  // N5008 [class.default.ctor]/1, [class.copy.ctor]/6: this constructor
  // is implicitly declared, not user-declared; aggregate detection
  // ([dcl.init.aggr]/1) must ignore it.  The flag rides on the function
  // type, mirroring #is_implicit_dtor.  default_cpctor builds on this
  // declarator too, so implicit copy/move constructors inherit it.
  decl.type().set("#is_implicit_ctor", true);
  decl.add_source_location()=source_location;

  decl.value() = code_blockt();
  decl.add(ID_cv).make_nil();
  decl.add(ID_throw_decl).make_nil();

  ctor.type().id(ID_constructor);
  ctor.add(ID_storage_spec).id(ID_cpp_storage_spec);
  ctor.add_to_operands(std::move(decl));
  ctor.add_source_location()=source_location;
}

/// Generate code for implicit default copy or move constructor.
/// \param symbol: the class
/// \param [out] cpctor: the generated constructor declaration
/// \param param_identifier_arg: identifier of the constructor's parameter
/// \param is_move: when true, generate a *move* constructor -- each base and
///   non-static data member is initialized from the corresponding subobject of
///   the argument cast to an xvalue (static_cast<T&&>), so overload resolution
///   selects the subobject's move constructor ([class.copy.ctor]/14).
void cpp_typecheckt::default_cpctor(
  const symbolt &symbol,
  cpp_declarationt &cpctor,
  const irep_idt &param_identifier_arg,
  bool is_move) const
{
  source_locationt source_location=symbol.type.source_location();

  source_location.set_function(
    id2string(symbol.base_name)+
    "::"+id2string(symbol.base_name)+
    "(const "+id2string(symbol.base_name)+" &)");

  // Produce default constructor first
  default_ctor(source_location, symbol.base_name, cpctor);
  cpp_declaratort &decl0=cpctor.declarators()[0];

  std::string param_identifier(id2string(param_identifier_arg));

  // Compound name
  const cpp_namet cppcomp(symbol.base_name, source_location);

  // Parameter name
  const cpp_namet cpp_parameter(param_identifier, source_location);

  // Parameter declarator
  cpp_declaratort parameter_tor;
  parameter_tor.add(ID_value).make_nil();
  parameter_tor.set(ID_name, cpp_parameter);
  parameter_tor.type() = reference_type(uninitialized_typet{});
  parameter_tor.add_source_location()=source_location;

  // Parameter declaration
  cpp_declarationt parameter_decl;
  parameter_decl.set(ID_type, ID_merged_type);
  auto &sub = to_type_with_subtypes(parameter_decl.type()).subtypes();
  sub.push_back(cppcomp.as_type());
  irept constnd(ID_const);
  sub.push_back(static_cast<const typet &>(constnd));
  parameter_decl.add_to_operands(std::move(parameter_tor));
  parameter_decl.add_source_location()=source_location;

  // Add parameter to function type
  decl0.add(ID_type).add(ID_parameters).get_sub().push_back(parameter_decl);
  decl0.add_source_location()=source_location;

  irept &initializers=decl0.add(ID_member_initializers);
  initializers.id(ID_member_initializers);

  // [class.copy.ctor]/15: the implicit copy constructor of a union copies the
  // object representation.  A union has no base classes and copying it
  // member-by-member is not meaningful (at most one member is active), so emit
  // a single whole-object copy `*this = other` and return.
  if(symbol.type.id() == ID_union)
  {
    exprt op0("explicit-typecast", pointer_type(cppcomp.as_type()));
    op0.copy_to_operands(exprt("cpp-this"));
    op0.add_source_location() = source_location;

    exprt op1("explicit-typecast", pointer_type(cppcomp.as_type()));
    op1.type().set(ID_C_reference, true);
    to_pointer_type(op1.type()).base_type().set(ID_C_constant, true);
    op1.get_sub().push_back(cpp_namet(param_identifier, source_location));
    op1.add_source_location() = source_location;

    code_frontend_assignt assign_code(dereference_exprt(op0), op1);
    assign_code.add_source_location() = source_location;
    initializers.move_to_sub(assign_code);
    return;
  }

  // First, we need to call the parent copy constructors
  for(const auto &b : to_struct_type(symbol.type).bases())
  {
    DATA_INVARIANT(b.id() == ID_base, "base class expression expected");

    const symbolt &parsymb = lookup(b.type());

    if(cpp_is_pod(parsymb.type))
    {
      // For POD bases, generate a direct assignment as an initializer
      // so it runs before member copies (correct C++ init order).
      // Use the resolved base type, not the unqualified name -- see
      // copy_parent ([class.copy.ctor]/14, the _Hashtable_ebo_helper
      // double-base shape).
      typet pod_base_t = b.type();
      pod_base_t.remove(ID_C_base_name);
      exprt op0("explicit-typecast", pointer_type(pod_base_t));
      op0.set(ID_C_direct_base_cast, true);
      op0.copy_to_operands(exprt("cpp-this"));
      op0.add_source_location() = source_location;

      exprt op1("explicit-typecast", pointer_type(pod_base_t));
      op1.set(ID_C_direct_base_cast, true);
      op1.type().set(ID_C_reference, true);
      to_pointer_type(op1.type()).base_type().set(ID_C_constant, true);
      op1.get_sub().push_back(cpp_namet(param_identifier, source_location));
      op1.add_source_location() = source_location;

      code_frontend_assignt assign_code(dereference_exprt(op0), op1);
      assign_code.add_source_location() = source_location;
      initializers.move_to_sub(assign_code);
    }
    else
    {
      irep_idt ctor_name=parsymb.base_name;

      // Call the parent copy/move constructor.  N5008 [class.copy.ctor]/14:
      // each base subobject is copied using its own copy constructor, applied
      // to the corresponding base subobject of the source.  Slice the source
      // parameter to a `const Base&` (rather than passing the whole derived
      // object) so overload resolution sees the base type: passing the derived
      // object would let a converting/forwarding constructor template in the
      // base (e.g. `Base(U&&)`) deduce `U` as the derived type and match more
      // closely than the base copy constructor, selecting an unintended
      // constructor ([over.match.best], [temp.deduct]).
      // For a defaulted MOVE constructor, [class.copy.ctor]/14: each base is
      // direct-initialized from the corresponding subobject of the argument
      // cast to an xvalue -- slice to `Base&&` instead, so overload resolution
      // selects the base's move constructor and its side effects run (e.g.
      // libstdc++'s __uniq_ptr_impl(__uniq_ptr_impl&&) nulls the moved-from
      // pointer).
      const cpp_namet cppname(ctor_name, source_location);

      // Build the slicing cast's target type from the resolved base type
      // (b.type(), a struct_tag) rather than the base's unqualified name: in
      // an EBO-recursive hierarchy such as std::tuple's _Tuple_impl /
      // _Head_base chain, the unqualified name is visible for several
      // distinct specializations at once and does not uniquely resolve.
      typet base_t = b.type();
      base_t.remove(ID_C_base_name);
      exprt base_ref("explicit-typecast", pointer_type(base_t));
      base_ref.set(ID_C_direct_base_cast, true);
      base_ref.type().set(ID_C_reference, true);
      if(is_move)
        base_ref.type().set(ID_C_rvalue_reference, true);
      else
        to_pointer_type(base_ref.type()).base_type().set(ID_C_constant, true);
      base_ref.get_sub().push_back(
        cpp_namet(param_identifier, source_location));
      base_ref.add_source_location() = source_location;

      codet mem_init(ID_member_initializer);
      mem_init.add_source_location()=source_location;
      mem_init.set(ID_member, cppname);
      // Record the specific base subobject's type so the initializer's
      // constructor lookup is scoped to that base (see `#base_type` in
      // typecheck_member_initializer); the unqualified base name alone is
      // ambiguous in the same hierarchies as above.
      mem_init.add("#base_type") = b.type();
      mem_init.add_to_operands(std::move(base_ref));
      initializers.move_to_sub(mem_init);
    }
  }

  // Then, we add the member initializers
  const struct_typet::componentst &components=
    to_struct_type(symbol.type).components();

  std::list<irep_idt> cpctor_vbases;
  if(symbol.type.id() == ID_struct)
    get_virtual_bases(to_struct_type(symbol.type), cpctor_vbases);

  for(const auto &mem_c : components)
  {
    // Take care of virtual tables
    if(mem_c.get_bool(ID_is_vtptr))
    {
      // a class with virtual bases installs them in
      // full_member_initialization, under `@most_derived' and before the
      // bases are constructed
      if(!cpctor_vbases.empty())
        continue;
      // the vtable of the most derived class sharing this pointer
      exprt address = vtable_pointer_value(symbol, mem_c);
      if(address.is_nil())
        continue;
      CHECK_RETURN(address.type() == mem_c.type());

      already_typechecked_exprt::make_already_typechecked(address);

      exprt ptrmember(ID_ptrmember);
      ptrmember.set(ID_component_name, mem_c.get_name());
      ptrmember.operands().push_back(exprt("cpp-this"));

      code_frontend_assignt assign(ptrmember, address);
      initializers.move_to_sub(assign);
      continue;
    }

    if(
      mem_c.get_bool(ID_from_base) || mem_c.get_bool(ID_is_type) ||
      mem_c.get_bool(ID_is_static) || mem_c.get_is_padding() ||
      mem_c.type().id() == ID_code)
    {
      continue;
    }

    const irep_idt &mem_name = mem_c.get_base_name();

    const cpp_namet cppname(mem_name, source_location);

    codet mem_init(ID_member_initializer);
    mem_init.set(ID_member, cppname);
    mem_init.add_source_location()=source_location;

    exprt memberexpr(ID_member);
    memberexpr.set(ID_component_cpp_name, cppname);
    memberexpr.copy_to_operands(cpp_parameter.as_expr());
    memberexpr.add_source_location()=source_location;

    if(mem_c.type().id() == ID_array)
    {
      memberexpr.set(ID_C_array_ini, true);
      mem_init.add_to_operands(std::move(memberexpr));
    }
    else if(
      is_move &&
      (mem_c.type().id() == ID_struct_tag || mem_c.type().id() == ID_union_tag))
    {
      // (for a scalar or bit-field member the xvalue is its value: the
      // member is copied -- casting a bit-field to an rvalue reference of
      // its type is not even expressible)
      // [class.copy.ctor]/14: a defaulted move constructor initializes each
      // non-static data member from the corresponding member of the argument
      // cast to an xvalue.  Wrap the source access in static_cast<T&&> so that
      // overload resolution selects the member's move constructor (falling
      // back to the copy constructor when there is no viable move
      // constructor).  For a scalar member the xvalue simply yields its value,
      // so this coincides with a copy.
      reference_typet rref = reference_type(mem_c.type());
      rref.set(ID_C_rvalue_reference, true);
      exprt cast("explicit-typecast", rref);
      cast.add_source_location() = source_location;
      cast.add_to_operands(std::move(memberexpr));
      mem_init.add_to_operands(std::move(cast));
    }
    else
      mem_init.add_to_operands(std::move(memberexpr));

    initializers.move_to_sub(mem_init);
  }
}

/// Generate declaration of the implicit default assignment operator
void cpp_typecheckt::default_assignop(
  const symbolt &symbol,
  cpp_declarationt &cpctor)
{
  source_locationt source_location=symbol.type.source_location();

  source_location.set_function(
    id2string(symbol.base_name)
    + "& "+
    id2string(symbol.base_name)+
    "::operator=( const "+id2string(symbol.base_name)+"&)");

  std::string arg_name("ref");

  cpctor.add(ID_storage_spec).id(ID_cpp_storage_spec);
  // operator= returns a reference to the class; for a union the class type is
  // a union_tag, not a struct_tag ([class.union]).
  cpctor.type().id(symbol.type.id() == ID_union ? ID_union_tag : ID_struct_tag);
  cpctor.type().add(ID_identifier).id(symbol.name);
  cpctor.operands().push_back(exprt(ID_cpp_declarator));
  cpctor.add_source_location()=source_location;

  cpp_declaratort &declarator =
    static_cast<cpp_declaratort &>(to_multi_ary_expr(cpctor).op0());
  declarator.add_source_location()=source_location;

  cpp_namet &declarator_name=declarator.name();
  typet &declarator_type=declarator.type();

  declarator_type.add_source_location()=source_location;

  declarator_name.id(ID_cpp_name);
  declarator_name.get_sub().push_back(irept(ID_operator));
  declarator_name.get_sub().push_back(irept("="));

  declarator_type.id(ID_function_type);
  declarator_type.add_subtype() = reference_type(uninitialized_typet{});
  to_type_with_subtype(declarator_type)
    .subtype()
    .add(ID_C_qualifier)
    .make_nil();
  // N5008 [class.copy.assign]/2: implicitly declared, not user-provided --
  // the mark __is_trivially_copyable reads ([class.prop]/1), mirroring
  // #is_implicit_ctor / #is_implicit_dtor
  declarator_type.set("#is_implicit_assign", true);

  exprt &args=static_cast<exprt&>(declarator.type().add(ID_parameters));
  args.add_source_location()=source_location;

  args.get_sub().push_back(irept(ID_cpp_declaration));

  cpp_declarationt &args_decl=
    static_cast<cpp_declarationt&>(args.get_sub().back());

  auto &args_decl_type_sub = to_type_with_subtypes(args_decl.type()).subtypes();

  args_decl.type().id(ID_merged_type);
  args_decl_type_sub.push_back(
    cpp_namet(symbol.base_name, source_location).as_type());

  args_decl_type_sub.push_back(typet(ID_const));
  args_decl.operands().push_back(exprt(ID_cpp_declarator));
  args_decl.add_source_location()=source_location;

  cpp_declaratort &args_decl_declor=
    static_cast<cpp_declaratort&>(args_decl.operands().back());

  args_decl_declor.name() = cpp_namet(arg_name, source_location);
  args_decl_declor.add_source_location()=source_location;

  args_decl_declor.type() = pointer_type(uninitialized_typet{});
  args_decl_declor.type().set(ID_C_reference, true);
  args_decl_declor.value().make_nil();
}

/// Generate code for the implicit default assignment operator
void cpp_typecheckt::default_assignop_value(
  const symbolt &symbol,
  cpp_declaratort &declarator,
  bool is_move)
{
  // save source location
  source_locationt source_location=declarator.source_location();
  declarator.make_nil();

  code_blockt block;

  std::string arg_name("ref");

  // [class.copy.assign]: the implicit copy-assignment operator of a union
  // copies the object representation.  A union has no bases and
  // member-by-member
  // copy is not meaningful, so emit a single whole-object copy `*this = ref`
  // via copy_parent (a frontend assignment, not an `operator=` call, which
  // would recurse) reusing the union's own type, then return *this.
  if(symbol.type.id() == ID_union)
  {
    copy_parent(source_location, union_tag_typet{symbol.name}, arg_name, block);
    block.add(code_returnt(
      dereference_exprt(exprt("cpp-this"), uninitialized_typet())));
    declarator.value() = std::move(block);
    declarator.value().add_source_location() = source_location;
    return;
  }

  // First, we copy the parents
  for(const auto &b : to_struct_type(symbol.type).bases())
  {
    DATA_INVARIANT(b.id() == ID_base, "base class expression expected");

    const symbolt &symb = lookup(b.type());

    // Check that the base class's copy assignment operator -- its move
    // assignment operator, if it declares one, for a move assignment
    // ([class.copy.assign]/12: the base is assigned as by an xvalue) -- is
    // accessible from the derived class.  Checking the first operator=
    // instead rejected the move assignment of std::optional<std::ifstream>,
    // whose base _Enable_copy_move deletes its copy assignment operator (a
    // deleted function is a component without access; CBMC's own
    // symtab2gb_parse_options.cpp, dog-fooding).
    const struct_typet &base_struct = to_struct_type(symb.type);
    const struct_union_typet::componentt *copy_assignment = nullptr;
    const struct_union_typet::componentt *move_assignment = nullptr;
    for(const auto &comp : base_struct.components())
    {
      if(
        comp.get_base_name() != "operator=" || comp.get_bool(ID_is_static) ||
        comp.get_bool(ID_from_base) || comp.type().id() != ID_code)
      {
        continue;
      }
      // [class.copy.assign]/1, /3: one parameter of type B, `cv B &' or
      // (for a move assignment operator) `cv B &&', after `this'
      const auto &parameters = to_code_type(comp.type()).parameters();
      if(parameters.size() != 2)
        continue;
      const typet &parameter_type = parameters[1].type();
      const bool from_rvalue = is_rvalue_reference(parameter_type);
      const typet &assigned_type =
        is_reference(parameter_type) || from_rvalue
          ? to_reference_type(parameter_type).base_type()
          : parameter_type;
      if(
        assigned_type.id() != ID_struct_tag ||
        to_struct_tag_type(assigned_type).get_identifier() != symb.name)
      {
        continue;
      }
      if(from_rvalue && move_assignment == nullptr)
        move_assignment = &comp;
      else if(!from_rvalue && copy_assignment == nullptr)
        copy_assignment = &comp;
    }
    const struct_union_typet::componentt *assignment =
      is_move && move_assignment != nullptr ? move_assignment : copy_assignment;
    cpp_scopet *saved_scope = cpp_scopes.current_scope_ptr;
    cpp_scopes.current_scope_ptr = &cpp_scopes.get_scope(symbol.name);
    if(
      assignment != nullptr && check_component_access(*assignment, base_struct))
    {
      cpp_scopes.current_scope_ptr = saved_scope;
      // an implicitly-declared operator= has no location of its own
      error().source_location =
        source_location.is_nil() ? symbol.location : source_location;
      error() << "base class '" << symb.base_name << "' of '"
              << symbol.base_name << "' has inaccessible "
              << (assignment == move_assignment ? "move" : "copy")
              << " assignment operator" << eom;
      throw 0;
    }
    cpp_scopes.current_scope_ptr = saved_scope;

    copy_parent(
      source_location,
      b.type(),
      arg_name,
      block,
      is_move,
      class_is_empty(base_struct));
  }

  // Then, we copy the members
  for(const auto &c : to_struct_type(symbol.type).components())
  {
    if(
      c.get_bool(ID_from_base) || c.get_bool(ID_is_type) ||
      c.get_bool(ID_is_static) || c.get_bool(ID_is_vtptr) ||
      c.get_is_padding() || c.type().id() == ID_code)
    {
      continue;
    }

    const irep_idt &mem_name = c.get_base_name();

    if(c.type().id() == ID_array)
    {
      const exprt &size_expr = to_array_type(c.type()).size();

      if(size_expr.id()==ID_infinity)
      {
        // error().source_location=object);
        // err << "cannot copy array of infinite size\n";
        // throw 0;
        continue;
      }

      const auto size = numeric_cast<mp_integer>(size_expr);
      CHECK_RETURN(size.has_value());
      CHECK_RETURN(*size >= 0);

      for(mp_integer i = 0; i < *size; ++i)
        copy_array(source_location, mem_name, i, arg_name, block);
    }
    else
    {
      copy_member(
        source_location, mem_name, arg_name, block, is_move, c.type());
    }
  }

  // Finally we add the return statement
  block.add(
    code_returnt(dereference_exprt(exprt("cpp-this"), uninitialized_typet())));

  declarator.value() = std::move(block);
  declarator.value().add_source_location() = source_location;
}

/// Check a constructor initialization-list. An initializer has to be a data
/// member declared in this class or a direct-parent constructor. If an invalid
/// initializer is found, then the method outputs an error message and throws
/// a 0 exception.
/// \param bases: the parents of the class
/// \param components: the components of the class
/// \param initializers: the constructor initializers
/// \param class_identifier: the identifier of the class being constructed
/// \param is_template_instance: the class is a template instance
void cpp_typecheckt::check_member_initializers(
  const struct_typet::basest &bases,
  const struct_typet::componentst &components,
  const irept &initializers,
  const irep_idt &class_identifier,
  bool is_template_instance)
{
  PRECONDITION(initializers.id() == ID_member_initializers);

  // N5008 [class.base.init]/1: a mem-initializer-id may also name an
  // INDIRECT virtual base (the most derived class initializes it, /13)
  std::list<irep_idt> virtual_base_ids;
  if(!class_identifier.empty())
  {
    const symbolt *class_symbol = symbol_table.lookup(class_identifier);
    if(class_symbol != nullptr && class_symbol->type.id() == ID_struct)
      get_virtual_bases(to_struct_type(class_symbol->type), virtual_base_ids);
  }
  const auto is_virtual_base = [&](const irep_idt &id)
  {
    return std::find(virtual_base_ids.begin(), virtual_base_ids.end(), id) !=
           virtual_base_ids.end();
  };

  for(const auto &initializer : initializers.get_sub())
  {
    PRECONDITION(initializer.is_not_nil());

    const cpp_namet &member_name=
      to_cpp_name(initializer.find(ID_member));

    bool has_template_args=member_name.has_template_args();

    if(has_template_args)
    {
      // it has to be a parent constructor
      typet member_type=(typet&) initializer.find(ID_member);
      // N5008 [temp.variadic]/16: drop an empty pack expansion from the base-id
      // before resolving (e.g. `_Tuple_impl<I+1, _Tail...>` with empty
      // `_Tail`); the unsubstituted pack reference would otherwise throw.
      drop_empty_pack_template_args(member_type);
      typecheck_type(member_type);

      // check for a direct parent (or a virtual base)
      bool ok =
        member_type.id() == ID_struct_tag &&
        is_virtual_base(to_struct_tag_type(member_type).get_identifier());
      for(const auto &b : bases)
      {
        if(
          to_struct_tag_type(member_type).get_identifier() ==
          to_struct_tag_type(b.type()).get_identifier())
        {
          ok=true;
          break;
        }
      }

      if(!ok)
      {
        // N5008 [temp.inst]/3.1: instantiating a class template
        // specialization instantiates only the DECLARATIONS of its
        // members; a mem-initializer list belongs to a constructor's
        // DEFINITION, whose semantic checks are deferred to its own
        // instantiation ([temp.inst]/4).  A name that cannot be
        // matched here (e.g. one denoting a still-incomplete base,
        // renamedt<ssa_exprt> with ssa_exprt forward-declared) is
        // checked again -- authoritatively -- when the constructor
        // body is converted.
        if(is_template_instance)
          continue;
        error().source_location=member_name.source_location();
        error() << "invalid initializer '" << member_name.to_string() << "'"
                << eom;
        throw 0;
      }
      return;
    }

    irep_idt base_name=member_name.get_base_name();
    bool ok=false;

    // First check if it matches a direct base class by name.
    // This handles the case where the base class name is not in scope
    // during template instantiation (e.g., out-of-class constructor
    // definition for a template class with a nested base class).
    for(const auto &b : bases)
    {
      if(b.type().id() != ID_struct_tag)
        continue;
      const irep_idt &base_id = to_struct_tag_type(b.type()).get_identifier();
      const symbolt &base_sym = lookup(base_id);
      if(base_sym.base_name == base_name)
      {
        ok = true;
        break;
      }
    }

    for(const irep_idt &vbase_id : virtual_base_ids)
    {
      if(lookup(vbase_id).base_name == base_name)
      {
        ok = true;
        break;
      }
    }

    if(ok)
      continue;

    for(const auto &c : components)
    {
      if(c.get_base_name() != base_name)
        continue;

      // Data member
      if(
        !c.get_bool(ID_from_base) && !c.get_bool(ID_is_static) &&
        c.type().id() != ID_code)
      {
        ok=true;
        break;
      }

      // Maybe it is a parent constructor?
      if(c.get_bool(ID_is_type))
      {
        if(c.type().id() != ID_struct_tag)
          continue;

        const symbolt &symb =
          lookup(to_struct_tag_type(c.type()).get_identifier());
        if(symb.type.id()!=ID_struct)
          break;

        // check for a direct parent
        for(const auto &b : bases)
        {
          if(symb.name == to_struct_tag_type(b.type()).get_identifier())
          {
            ok=true;
            break;
          }
        }
        continue;
      }

      // Parent constructor
      if(
        c.get_bool(ID_from_base) && !c.get_bool(ID_is_type) &&
        !c.get_bool(ID_is_static) && c.type().id() == ID_code &&
        to_code_type(c.type()).return_type().id() == ID_constructor)
      {
        typet member_type=(typet&) initializer.find(ID_member);
        typecheck_type(member_type);

        // check for a direct parent
        for(const auto &b : bases)
        {
          if(
            member_type.get(ID_identifier) ==
            to_struct_tag_type(b.type()).get_identifier())
          {
            ok=true;
            break;
          }
        }
        break;
      }

      // Delegating constructor (C++11): the initializer names the
      // class's own constructor
      if(
        !c.get_bool(ID_from_base) && !c.get_bool(ID_is_type) &&
        !c.get_bool(ID_is_static) && c.type().id() == ID_code &&
        to_code_type(c.type()).return_type().id() == ID_constructor)
      {
        ok = true;
        break;
      }
    }

    // [class.union.anon]: a member of an anonymous union/struct member of this
    // class may be named directly in the member-initializer list.  Recognise
    // it before the type-name fallback below, which would otherwise emit a
    // (caught, but error-count-bumping) "no match" diagnostic for the name.
    if(!ok)
    {
      const namespacet ns(symbol_table);
      const struct_tag_typet class_tag{class_identifier};
      if(
        !class_identifier.empty() &&
        symbol_table.has_symbol(class_identifier) &&
        has_component_rec(class_tag, base_name, ns))
        ok = true;
    }

    if(!ok)
    {
      // Try resolving as a type name
      typet member_type = (typet &)initializer.find(ID_member);
      try
      {
        typecheck_type(member_type);
      }
      catch(...)
      {
        member_type.make_nil();
      }

      if(member_type.id() == ID_struct_tag)
      {
        // Delegating constructor (C++11): the initializer names the
        // class's own type.
        if(
          !class_identifier.empty() &&
          to_struct_tag_type(member_type).get_identifier() == class_identifier)
        {
          ok = true;
        }

        if(is_virtual_base(to_struct_tag_type(member_type).get_identifier()))
          ok = true;

        for(const auto &b : bases)
        {
          if(
            to_struct_tag_type(member_type).get_identifier() ==
            to_struct_tag_type(b.type()).get_identifier())
          {
            ok = true;
            break;
          }
        }
      }
    }

    if(!ok)
    {
      // See the [temp.inst]/3.1 note above: for a template instance the
      // authoritative check happens when the member's definition is
      // instantiated.
      if(is_template_instance)
        continue;
      error().source_location=member_name.source_location();
      error() << "invalid initializer '" << base_name << "'" << eom;
      throw 0;
    }
  }
}

/// best-effort source location of a member-initializer irept
static source_locationt source_location_of(const irept &initializer)
{
  const irept &loc = initializer.find(ID_C_source_location);
  if(loc.is_not_nil())
    return static_cast<const source_locationt &>(loc);
  return source_locationt();
}

/// Build the full initialization list of the constructor. First, all the
/// direct-parent constructors are called. Second, all the non-pod data members
/// are initialized.
///
///    Note: The initialization order follows the declaration order.
/// \param struct_union_type: the class/struct/union
/// \param [out] initializers: the constructor initializers
void cpp_typecheckt::full_member_initialization(
  const struct_union_typet &struct_union_type,
  irept &initializers)
{
  const struct_union_typet::componentst &components=
    struct_union_type.components();

  PRECONDITION(initializers.id() == ID_member_initializers);

  bool has_virtual_bases = false;
  if(struct_union_type.id() == ID_struct)
  {
    std::list<irep_idt> vbase_ids;
    get_virtual_bases(to_struct_type(struct_union_type), vbase_ids);
    has_virtual_bases = !vbase_ids.empty();
  }

  // For a class with virtual bases: `if(@most_derived)' followed by the
  // installation of all the complete object's virtual pointers.
  const auto install_vptrs = [&]() -> codet
  {
    code_blockt vptr_block;
    const symbolt *class_symbol;
    if(!lookup(struct_union_type.get(ID_name), class_symbol))
    {
      // the non-virtual part's pointers first: a virtual base's pointer is
      // reached through this class's own (just installed) vtable
      for(int pass = 0; pass < 2; ++pass)
      {
        for(const auto &c : components)
        {
          if(
            !c.get_bool(ID_is_vtptr) ||
            c.get(ID_C_virtual_base).empty() != (pass == 0))
          {
            continue;
          }
          exprt address = vtable_pointer_value(*class_symbol, c);
          if(address.is_nil())
            continue;
          already_typechecked_exprt::make_already_typechecked(address);
          exprt ptrmember(ID_ptrmember);
          ptrmember.set(ID_component_name, c.get_name());
          ptrmember.set("#complete_object", true);
          ptrmember.operands().push_back(exprt("cpp-this"));
          vptr_block.add(code_frontend_assignt(ptrmember, address));
        }
      }
    }
    return code_ifthenelset(
      cpp_namet("@most_derived").as_expr(), std::move(vptr_block));
  };

  // N5008 [temp.variadic]/16: normalise each member-initializer's base-id by
  // dropping pack-expansion arguments over empty packs (e.g.
  // `_Tuple_impl<I+1, _Tail...>` -> `_Tuple_impl<I+1>`), in place so the
  // base-id stays clean when later moved into the final list and type-checked.
  for(auto &initializer : initializers.get_sub())
  {
    irept &member = initializer.add(ID_member);
    if(member.is_not_nil())
      drop_empty_pack_template_args(member);
  }

  // Per [temp.variadic]/16: remove empty pack expansion
  // expressions from member initializer arguments.
  if(!template_map.pack_size_map.empty())
  {
    std::set<std::string> ep_names;
    for(const auto &ps : template_map.pack_size_map)
      if(ps.second == 0)
      {
        const std::string f = id2string(ps.first);
        auto p = f.rfind("::");
        ep_names.insert(p != std::string::npos ? f.substr(p + 2) : f);
      }
    if(!ep_names.empty())
    {
      std::function<bool(const irept &)> refs_empty_pack =
        [&](const irept &n) -> bool
      {
        // N5008 [expr.sizeof]/4: `sizeof...(P)' of an empty pack is 0, a
        // valid operand -- not an expansion to drop
        if(n.id() == ID_sizeof)
          return false;
        if(n.id() == ID_template_parameter_symbol_type)
        {
          const std::string f = id2string(n.get(ID_identifier));
          auto p = f.rfind("::");
          if(ep_names.count(p != std::string::npos ? f.substr(p + 2) : f))
            return true;
        }
        if(n.id() == ID_name && ep_names.count(id2string(n.get(ID_identifier))))
          return true;
        for(const auto &s : n.get_sub())
          if(refs_empty_pack(s))
            return true;
        for(const auto &ns : n.get_named_sub())
          if(refs_empty_pack(ns.second))
            return true;
        return false;
      };
      for(auto &init : initializers.get_sub())
      {
        auto &subs = init.get_sub();
        subs.erase(
          std::remove_if(
            subs.begin(),
            subs.end(),
            [&](const irept &s) { return refs_empty_pack(s); }),
          subs.end());
      }
    }
  }

  // Delegating constructors (C++11) delegate to another constructor of the
  // same class.  N5008 [class.base.init]/6: if a mem-initializer-id
  // designates the constructor's class, the constructor is a delegating
  // constructor and no base class or member initialization takes place.
  // Per [class.base.init]/2 an unqualified mem-initializer-id is looked up
  // in the scope of the constructor's class, where a name equal to the
  // class's own name finds the injected-class-name ([class.pre]) -- i.e.
  // the class itself.  Compare against the class's name directly: scanning
  // the class's components for an already-declared constructor (as done
  // previously) made recognition declaration-order dependent, because a
  // delegating constructor declared before its target sees no constructor
  // component yet.  (A non-static data member cannot share the name of its
  // class, [class.mem.general], so a matching simple name can only mean
  // delegation.)
  if(struct_union_type.id() == ID_struct)
  {
    // The tag is qualified for nested classes ("outer::inner") and may
    // carry template arguments for class template specializations
    // ("S<tag-T>"); the injected-class-name is the plain final component
    // ([class.pre]).  The component boundary is the last "::" OUTSIDE
    // angle brackets -- a naive rfind("::") could land inside a template
    // argument.
    std::string class_base_name = id2string(struct_union_type.get(ID_tag));
    {
      std::size_t depth = 0;
      std::size_t final_component = 0;
      for(std::size_t i = 0; i + 1 < class_base_name.size(); ++i)
      {
        if(class_base_name[i] == '<')
          ++depth;
        else if(class_base_name[i] == '>' && depth > 0)
          --depth;
        else if(
          depth == 0 && class_base_name[i] == ':' &&
          class_base_name[i + 1] == ':')
        {
          final_component = i + 2;
        }
      }
      class_base_name.erase(0, final_component);
      const std::size_t angle = class_base_name.find('<');
      if(angle != std::string::npos)
        class_base_name.erase(angle);
    }
    for(const auto &initializer : initializers.get_sub())
    {
      const cpp_namet &member_name = to_cpp_name(initializer.find(ID_member));
      if(
        member_name.is_simple_name() && !class_base_name.empty() &&
        id2string(member_name.get_base_name()) == class_base_name)
      {
        // The initializer designates the constructor's class: delegating.
        return;
      }
    }
  }

  irept final_initializers(ID_member_initializers);

  if(struct_union_type.id()==ID_struct)
  {
    // First, if we are the most-derived object, then
    // we need to construct the virtual bases
    std::list<irep_idt> vbases;
    get_virtual_bases(to_struct_type(struct_union_type), vbases);

    if(!vbases.empty())
    {
      // Itanium C++ ABI 5.1.4 (complete-object constructor): the complete
      // object's virtual pointers are installed FIRST -- before any base
      // constructor runs -- because a base-object constructor (C2, called
      // with `@most_derived' false) leaves the pointers alone, and its body
      // may reach a virtual base member only through the vtable's virtual-
      // base offsets, which are those of this most derived object.  (The
      // ABI's construction vtables, which additionally keep virtual calls
      // during a base's construction dispatching to that base's overriders
      // per N5008 [class.cdtor]/4, are not modelled: such a call reaches
      // the most derived class's overrider.)
      {
        codet vptrs = install_vptrs();
        final_initializers.move_to_sub(vptrs);
      }

      // N5008 [class.base.init]/13.1: the virtual bases are constructed by
      // the most derived class, a virtual base after the virtual bases of
      // its own hierarchy (`W' before `V : virtual W').  get_virtual_bases
      // lists them in inheritance graph (layout) order.
      code_blockt block;
      std::list<irep_idt> construction_order;
      std::function<void(const irep_idt &)> add_vbase =
        [&](const irep_idt &vbase_id)
      {
        if(
          std::find(
            construction_order.begin(), construction_order.end(), vbase_id) !=
          construction_order.end())
          return;
        const symbolt &symb = lookup(vbase_id);
        if(symb.type.id() == ID_struct)
        {
          std::list<irep_idt> own;
          get_virtual_bases(to_struct_type(symb.type), own);
          for(const auto &o : own)
            add_vbase(o);
        }
        construction_order.push_back(vbase_id);
      };
      for(const auto &v : vbases)
        add_vbase(v);

      for(const auto &vbase_id : construction_order)
      {
        const symbolt &symb = lookup(vbase_id);

        // N5008 [class.base.init]/1: a mem-initializer may name a virtual
        // base, direct or indirect ([class.base.init]/7 -- it is then the
        // one that initializes it in the most derived class's constructor)
        std::optional<irept> user_initializer;
        for(const irept &initializer : initializers.get_sub())
        {
          if(initializer.find(ID_member).id() != ID_cpp_name)
            continue;
          const cpp_namet &name = to_cpp_name(initializer.find(ID_member));
          const irept &recorded = initializer.find("#base_type");
          if(recorded.is_not_nil())
          {
            const typet &recorded_t = static_cast<const typet &>(recorded);
            if(
              recorded_t.id() == ID_struct_tag &&
              to_struct_tag_type(recorded_t).get_identifier() == vbase_id)
            {
              user_initializer = initializer;
              break;
            }
            continue;
          }
          bool is_data = false;
          for(const auto &c : components)
          {
            if(
              c.get_base_name() == name.get_base_name() &&
              c.type().id() != ID_code && !c.get_bool(ID_is_type))
            {
              is_data = true;
              break;
            }
          }
          if(is_data)
            continue;
          if(
            !name.has_template_args() && name.get_base_name() == symb.base_name)
          {
            user_initializer = initializer;
            break;
          }
          // the type the mem-initializer-id denotes (a qualified name, a
          // template-id, a typedef or a template parameter)
          try
          {
            typet member_type =
              static_cast<const typet &>(initializer.find(ID_member));
            drop_empty_pack_template_args(member_type);
            typecheck_type(member_type);
            if(
              member_type.id() == ID_struct_tag &&
              to_struct_tag_type(member_type).get_identifier() == vbase_id)
            {
              user_initializer = initializer;
              break;
            }
          }
          catch(...)
          {
          }
        }

        if(user_initializer.has_value())
        {
          codet mem_init = static_cast<const codet &>(*user_initializer);
          // #base_type makes typecheck_member_initializer resolve the name
          // in the base's own scope, where a typedef-name of the derived
          // class (`: __ios_type()', libstdc++'s basic_ostream,
          // [class.base.init]/3) is unknown: name the base itself
          const cpp_namet base_name{symb.base_name};
          mem_init.set(ID_member, base_name);
          mem_init.add("#base_type") = struct_tag_typet(vbase_id);
          block.move_to_sub(mem_init);
        }
        else if(!cpp_is_pod(symb.type))
        {
          // default initializer
          const cpp_namet cppname(symb.base_name);

          codet mem_init(ID_member_initializer);
          mem_init.set(ID_member, cppname);
          mem_init.add("#base_type") = struct_tag_typet(vbase_id);
          block.move_to_sub(mem_init);
        }
        else if(has_default_member_initializer(struct_tag_typet{vbase_id}))
        {
          // N5008 [class.base.init]/9.1, [class.default.ctor]/4: a virtual
          // base not named in the mem-initializer-list is
          // default-initialized by its (implicit, non-trivial) default
          // constructor, which applies its default member initializers
          // (libstdc++'s basic_ios, a virtual base of basic_ostream:
          // `const __num_put_type *_M_num_put = nullptr').  cpp_is_pod
          // ignores NSDMIs, so no constructor exists to call: apply them
          // to the virtual base's (flattened) members, as for a
          // non-virtual base below.
          for(const auto &c : components)
          {
            if(
              !c.get_bool(ID_from_base) || c.get_bool(ID_is_type) ||
              c.get_bool(ID_is_static) || c.type().id() == ID_code ||
              c.get_is_padding() || c.get(ID_C_virtual_base) != vbase_id)
            {
              continue;
            }
            const irept &default_val = c.find(ID_C_default_value);
            if(default_val.is_not_nil())
            {
              codet mem_init(ID_member_initializer);
              mem_init.set(ID_member, cpp_namet(c.get_base_name()));
              mem_init.set("#component_name", c.get_name());
              mem_init.copy_to_operands(
                static_cast<const exprt &>(default_val));
              block.move_to_sub(mem_init);
            }
            else if(has_default_member_initializer(c.type()))
            {
              codet mem_init(ID_member_initializer);
              mem_init.set(ID_member, cpp_namet(c.get_base_name()));
              mem_init.set("#component_name", c.get_name());
              block.move_to_sub(mem_init);
            }
          }
        }
      }

      code_ifthenelset cond(
        cpp_namet("@most_derived").as_expr(), std::move(block));
      final_initializers.move_to_sub(cond);
    }

    // Subsequently, we need to call the non-POD parent constructors (the
    // direct virtual bases were dealt with above, with the indirect ones)
    const std::vector<irep_idt> bases_with_virtual_bases =
      construction_vtable_bases(struct_union_type.get(ID_name));
    // the restore of the pointers saved for the previous base, which follows
    // that base's construction (typecheck_base_construction_vtables)
    std::optional<codet> pending_restore;
    std::size_t base_index = 0;
    for(const auto &b : to_struct_type(struct_union_type).bases())
    {
      DATA_INVARIANT(b.id() == ID_base, "base class expression expected");

      if(pending_restore.has_value())
      {
        final_initializers.move_to_sub(*pending_restore);
        pending_restore.reset();
      }

      if(b.get_bool(ID_virtual))
        continue;

      // Itanium C++ ABI 2.6.2 / N5008 [class.cdtor]/4: a base subobject
      // constructed by a base-object constructor of this class gets tables
      // with its own overriders and the offsets of the complete object
      // being constructed, built from the virtual pointers in place (the
      // ABI passes a VTT); the complete-object case uses the construction
      // tables installed below
      // A dynamic base without virtual bases installs its own tables, which
      // the pointers of this subobject share: they are saved and restored
      // around its construction as well.
      const irep_idt base_id = to_struct_tag_type(b.type()).get_identifier();
      const bool base_has_virtual_bases =
        std::find(
          bases_with_virtual_bases.begin(),
          bases_with_virtual_bases.end(),
          base_id) != bases_with_virtual_bases.end();
      if(
        has_virtual_bases &&
        (base_has_virtual_bases || !vtable_pointer_component(base_id).empty()))
      {
        codet before{"cpp_base_construction_vtables"};
        before.set(ID_base, base_id);
        before.set("#save_only", !base_has_virtual_bases);
        before.set("#index", std::to_string(base_index));
        before.add_source_location() = struct_union_type.source_location();
        codet after = before;
        after.set("#restore", true);
        pending_restore = std::move(after);
        final_initializers.move_to_sub(before);
      }
      ++base_index;

      const symbolt &ctorsymb = lookup(b.type());

      // Itanium C++ ABI 2.6.2 / N5008 [class.cdtor]/4: while a base with
      // virtual bases is constructed (its base-object constructor installs
      // no virtual pointers), its subobject's pointers hold the
      // construction vtables of THIS complete object -- the base's
      // overriders with this object's virtual-base offsets -- so that a
      // virtual call from the base's constructor reaches the base's
      // overrider.  Only the complete object knows the offsets: a
      // base-object constructor of this class leaves the tables its own
      // caller installed (a documented approximation for deeper levels;
      // the ABI passes a VTT for those).
      if(struct_union_type.id() == ID_struct)
      {
        const symbolt *class_symbol;
        if(!lookup(struct_union_type.get(ID_name), class_symbol))
        {
          code_blockt installs;
          for(auto &install : construction_vtable_installs(
                *class_symbol, to_struct_tag_type(b.type()).get_identifier()))
          {
            already_typechecked_exprt::make_already_typechecked(install.second);
            exprt ptrmember(ID_ptrmember);
            ptrmember.set(ID_component_name, install.first.get_name());
            ptrmember.set("#complete_object", true);
            ptrmember.operands().push_back(exprt("cpp-this"));
            installs.add(code_frontend_assignt(ptrmember, install.second));
          }
          if(!installs.statements().empty())
          {
            codet cond = code_ifthenelset(
              cpp_namet("@most_derived").as_expr(), std::move(installs));
            final_initializers.move_to_sub(cond);
          }
        }
      }

      if(cpp_is_pod(ctorsymb.type))
      {
        // N5008 [class.default.ctor]/3 + [class.base.init]/9.1: a default
        // member initializer makes a class's default constructor
        // non-trivial, and a base subobject not named in the
        // mem-initializer-list is initialized by that constructor -- its
        // NSDMIs must take effect.  CBMC's cpp_is_pod does not consider
        // NSDMIs, so no constructor was synthesized for such a base and
        // the skip below silently dropped its initializers (a
        // default-constructed derived object had nondet members; the
        // std::optional _Optional_payload_base::_M_engaged shape).  Apply
        // the base's initializers here, through the flattened `from_base`
        // components, mirroring the member NSDMI branches below: a
        // component with its own #default_value is initialized from it,
        // and a component whose TYPE transitively carries NSDMIs is
        // default-constructed (cpp_constructor applies them recursively).
        // Only for a base not named in the mem-initializer-list, and only
        // for non-virtual bases (the @most_derived machinery is for
        // constructor-called bases).
        if(has_default_member_initializer(b.type()) && !b.get_bool(ID_virtual))
        {
          // N5008 [dcl.init.general]/16.4, 9.1: an EXPLICIT empty initializer
          // for the base (`D() : B() {}` / `: B{}`) value-initializes it, which
          // -- the default constructor being non-trivial because of the NSDMI
          // -- also applies the default member initializers.  Only an
          // initializer WITH arguments (copy-initialization from another
          // object) supersedes them.
          bool named = false;
          for(const irept &initializer : initializers.get_sub())
          {
            if(initializer.find(ID_member).id() != ID_cpp_name)
              continue;
            if(
              to_cpp_name(initializer.find(ID_member)).get_base_name() ==
                ctorsymb.base_name &&
              static_cast<const exprt &>(initializer).has_operands())
            {
              named = true;
              break;
            }
          }
          if(!named)
          {
            // members of this base: the flattened components declared in
            // the base itself -- reached through exactly this direct base
            // ([class.mi]/4: when the base class occurs more than once, its
            // other subobjects are initialized by their own classes)
            const irep_idt base_id =
              to_struct_tag_type(b.type()).get_identifier();
            for(const auto &c : components)
            {
              if(
                !c.get_bool(ID_from_base) || c.get_bool(ID_is_type) ||
                c.get_bool(ID_is_static) || c.type().id() == ID_code ||
                c.get_is_padding())
              {
                continue;
              }
              const auto &path = c.find(ID_C_subobject_path).get_sub();
              if(path.size() != 1 || path.front().id() != base_id)
                continue;
              // the component itself (#component_name): its name may be
              // hidden by a member of this class or be that of another
              // subobject's member as well
              const irept &default_val = c.find(ID_C_default_value);
              if(default_val.is_not_nil())
              {
                codet mem_init(ID_member_initializer);
                mem_init.set(ID_member, cpp_namet(c.get_base_name()));
                mem_init.set("#component_name", c.get_name());
                mem_init.copy_to_operands(
                  static_cast<const exprt &>(default_val));
                final_initializers.move_to_sub(mem_init);
              }
              else if(has_default_member_initializer(c.type()))
              {
                codet mem_init(ID_member_initializer);
                mem_init.set(ID_member, cpp_namet(c.get_base_name()));
                mem_init.set("#component_name", c.get_name());
                final_initializers.move_to_sub(mem_init);
              }
            }
          }
        }

        // N5008 [class.base.init]/7: a mem-initializer WITH an
        // expression-list initializes the (POD) base subobject from it
        // -- `wrapt(payloadt v) : payloadt(v)` copy-initializes the
        // base.  This branch previously dropped such initializers
        // silently (the base stayed nondeterministic; wrong code).  The
        // mem-initializer-id may also name the base via a TEMPLATE
        // PARAMETER ([class.base.init]/3: any name denoting the type,
        // goto-symex/renamed.h's `renamedt(underlyingt v) :
        // underlyingt(v)`), so match by name first and by resolved type
        // second.  Lower to an assignment through the sliced base
        // lvalue, the same shape copy_parent emits.
        for(const irept &initializer : initializers.get_sub())
        {
          if(initializer.find(ID_member).id() != ID_cpp_name)
            continue;
          const cpp_namet &init_name = to_cpp_name(initializer.find(ID_member));
          const exprt &init_expr = static_cast<const exprt &>(initializer);
          // an empty initializer of a base with default member initializers
          // is handled above
          if(
            init_expr.operands().empty() &&
            has_default_member_initializer(b.type()))
          {
            continue;
          }
          bool names_this_base =
            !init_name.has_template_args() &&
            init_name.get_base_name() == ctorsymb.base_name;
          if(!names_this_base)
          {
            // resolved-type match (template parameter or typedef).  Skip
            // names of data members outright, and suppress diagnostics
            // and the error count for the probe: an initializer naming a
            // MEMBER must not surface a bogus "found no match" from this
            // speculative type resolution.
            bool is_member_name = false;
            for(const auto &c : components)
            {
              if(
                c.get_base_name() == init_name.get_base_name() &&
                c.type().id() != ID_code && !c.get_bool(ID_is_type))
              {
                is_member_name = true;
                break;
              }
            }
            if(!is_member_name)
            {
              // N5008 [temp.param]/7.1: within the instance, a template
              // parameter denotes its bound argument -- consult the
              // active template map FIRST (scope-based resolution of
              // the parameter fails when the class is completed from a
              // re-elaboration context, [temp.point]).
              const std::string want = id2string(init_name.get_base_name());
              for(const auto &te : template_map.type_map)
              {
                const std::string key = id2string(te.first);
                const auto pos = key.rfind("::");
                if(
                  (pos != std::string::npos ? key.substr(pos + 2) : key) ==
                    want &&
                  te.second.id() == ID_struct_tag &&
                  to_struct_tag_type(te.second).get_identifier() ==
                    to_struct_tag_type(b.type()).get_identifier())
                {
                  names_this_base = true;
                  break;
                }
              }
            }
            if(!is_member_name && !names_this_base)
            {
              const std::size_t errors_before =
                get_message_handler().get_message_count(messaget::M_ERROR);
              try
              {
                sfinae_contextt sfinae_guard{*this};
                typet named_type =
                  static_cast<const typet &>(initializer.find(ID_member));
                typecheck_type(named_type);
                names_this_base =
                  named_type.id() == ID_struct_tag &&
                  to_struct_tag_type(named_type).get_identifier() ==
                    to_struct_tag_type(b.type()).get_identifier();
              }
              catch(...)
              {
                // not a type
              }
              get_message_handler().set_message_count(
                messaget::M_ERROR, errors_before);
            }
          }
          if(!names_this_base)
            continue;

          // C++17 [dcl.init]/17.6.2: before C++20 a parenthesized
          // expression-list initializes the base by a constructor only,
          // which typecheck_member_initializer resolves (aggregate
          // initialization from it is N5008 [dcl.init.general]/16.6.2.2)
          if(
            initializer.get_bool(ID_C_paren_init) &&
            config.cpp.cpp_standard < configt::cppt::cpp_standardt::CPP20)
          {
            final_initializers.get_sub().push_back(initializer);
            break;
          }

          // N5008 [intro.object]/8, 10: an empty base subobject has zero size
          // and may share its address with other subobjects; the trivial
          // initialization from the expression-list stores nothing.
          // Assigning the class's one-byte complete-object representation
          // overwrote the first byte of what the derived object stores
          // there (libc++'s __tuple_leaf<1, placeholders::__ph<1>> over the
          // bound pointer of std::bind(&S::f, &s, _1)).  The operands are
          // still evaluated, for their side effects.
          if(class_is_empty(follow_tag(to_struct_tag_type(b.type()))))
          {
            for(const auto &op : init_expr.operands())
            {
              code_expressiont evaluate{op};
              evaluate.add_source_location() = source_location_of(initializer);
              final_initializers.move_to_sub(evaluate);
            }
            break;
          }

          typet base_t = b.type();
          base_t.remove(ID_C_base_name);
          exprt lhs_ptr("explicit-typecast", pointer_type(base_t));
          lhs_ptr.set(ID_C_direct_base_cast, true);
          lhs_ptr.copy_to_operands(exprt("cpp-this"));
          lhs_ptr.add_source_location() = source_location_of(initializer);
          dereference_exprt lhs(lhs_ptr);
          // N5008 [class.base.init]/7: the expression-list or braced-init-
          // list initializes the base subobject, which for an aggregate can
          // be MEMBER-WISE (`Derived() : Base{42}` with `struct Base
          // { int x; }`, [dcl.init.list]/3.4 / [dcl.init.aggr]) -- only a
          // single operand of the base's own type is a whole-object copy.
          // Assigning the bare operand mis-typechecked the aggregate form
          // ("invalid implicit conversion from 'signed int' to 'struct
          // Base'"), and a multi-operand list was dropped altogether (the
          // size()!=1 guard above; nondet base).  Route the operands
          // through an explicit-constructor-call expression instead: its
          // typecheck performs copy-initialization for the same-type form
          // and aggregate initialization otherwise.
          if(init_expr.operands().empty())
          {
            // N5008 [dcl.init.general]/9.1, [class.base.init]/7: an
            // empty mem-initializer `B()' / `B{}' value-initializes the
            // base; a POD base (no user-provided constructor) is
            // zero-initialized.  It was left uninitialized.
            const auto zero = itanium_abi_cpp_zero_initializer(
              base_t, source_location_of(initializer), *this);
            if(zero.has_value())
            {
              code_frontend_assignt assign_code(std::move(lhs), *zero);
              assign_code.add_source_location() =
                source_location_of(initializer);
              final_initializers.move_to_sub(assign_code);
            }
            break;
          }
          exprt rhs("explicit-constructor-call", base_t);
          rhs.add_source_location() = source_location_of(initializer);
          exprt init_list(ID_initializer_list);
          init_list.operands() = init_expr.operands();
          init_list.add_source_location() = source_location_of(initializer);
          rhs.add_to_operands(std::move(init_list));
          code_frontend_assignt assign_code(std::move(lhs), std::move(rhs));
          assign_code.add_source_location() = source_location_of(initializer);
          final_initializers.move_to_sub(assign_code);
          break;
        }
        continue;
      }

      irep_idt ctor_name=ctorsymb.base_name;

      // Check if the initialization list of the constructor
      // explicitly calls the parent constructor.
      bool found=false;

      const irept::subt &inits_sub = initializers.get_sub();
      for(std::size_t init_idx = 0; init_idx < inits_sub.size(); ++init_idx)
      {
        irept initializer = inits_sub[init_idx];
        const cpp_namet &member_name=
          to_cpp_name(initializer.find(ID_member));

        bool has_template_args=member_name.has_template_args();

        if(!has_template_args)
        {
          irep_idt base_name=member_name.get_base_name();

          // check if the initializer is a data
          bool is_data=false;

          for(const auto &c : components)
          {
            if(
              c.get_base_name() == base_name && c.type().id() != ID_code &&
              !c.get_bool(ID_is_type))
            {
              is_data=true;
              break;
            }
          }

          // [class.union.anon]: a member of an anonymous union/struct member
          // is a member of this class, so an initializer naming one is a data
          // initializer (not a base-class initializer) -- do not try to
          // type-check the name as a base-class type below.
          if(!is_data)
          {
            const namespacet ns(symbol_table);
            for(const auto &c : components)
            {
              if(
                c.get_anonymous() &&
                (c.type().id() == ID_union_tag ||
                 c.type().id() == ID_struct_tag) &&
                has_component_rec(c.type(), base_name, ns))
              {
                is_data = true;
                break;
              }
            }
          }

          if(is_data)
            continue;
        }

        typet member_type=
          static_cast<const typet&>(initializer.find(ID_member));

        // N5008 [class.base.init]/3: a mem-initializer-id designates
        // the base subobject by the TYPE it denotes.  An initializer
        // that already records the exact base (`#base_type`, set for
        // synthesized copy/move-constructor initializers and resolved
        // explicit ones) is matched by that type -- matching such an
        // initializer by NAME cross-wired same-named bases: with two
        // bases from one class template (libc++ tuple's
        // `__tuple_leaf<takeish>` and `__tuple_leaf<tuple<int>>`), each
        // base's scan re-matched the FIRST `__tuple_leaf` initializer,
        // so the second base was initialized against the first base's
        // recorded type and the constructor call failed to resolve.
        {
          const irept &recorded = initializer.find("#base_type");
          if(recorded.is_not_nil())
          {
            const typet &recorded_t = static_cast<const typet &>(recorded);
            if(
              recorded_t.id() == ID_struct_tag &&
              to_struct_tag_type(recorded_t).get_identifier() ==
                to_struct_tag_type(b.type()).get_identifier())
            {
              final_initializers.move_to_sub(initializer);
              found = true;
              break;
            }
            // recorded for a DIFFERENT base: not this one
            continue;
          }
        }

        // Next, try matching by base class name directly -- this
        // avoids type resolution failures during template instantiation
        // when the base class name is not in scope.
        {
          irep_idt init_base_name =
            to_cpp_name(initializer.find(ID_member)).get_base_name();
          // [class.base.init]/3: `leaf<0, int>' and `leaf<1, long>' share
          // the name `leaf' but denote different bases (the pack-expanded
          // mem-initializers of libc++'s __tuple_impl); a template-id is
          // matched by the type it denotes when that resolves
          // (not for a still unexpanded pack expansion `leaf<T>(u)...',
          // whose pattern names every element)
          std::function<bool(const irept &)> has_ellipsis =
            [&has_ellipsis](const irept &node)
          {
            if(node.get_bool(ID_ellipsis))
              return true;
            for(const auto &sub : node.get_sub())
              if(has_ellipsis(sub))
                return true;
            for(const auto &named : node.get_named_sub())
              if(has_ellipsis(named.second))
                return true;
            return false;
          };
          bool other_specialization = false;
          if(
            has_template_args && ctorsymb.base_name == init_base_name &&
            !has_ellipsis(initializer))
          {
            const std::size_t errors_before =
              get_message_handler().get_message_count(messaget::M_ERROR);
            try
            {
              sfinae_contextt sfinae_guard{*this};
              typet resolved = member_type;
              drop_empty_pack_template_args(resolved);
              typecheck_type(resolved);
              other_specialization =
                resolved.id() == ID_struct_tag &&
                to_struct_tag_type(resolved).get_identifier() !=
                  to_struct_tag_type(b.type()).get_identifier();
            }
            catch(...)
            {
            }
            get_message_handler().set_message_count(
              messaget::M_ERROR, errors_before);
          }
          if(other_specialization)
            continue;
          if(ctorsymb.base_name == init_base_name)
          {
            final_initializers.move_to_sub(initializer);
            found = true;
            break;
          }
        }

        drop_empty_pack_template_args(member_type);

        // N5008 [temp.param]/7.1, [temp.dep.type]/3 + [class.base.init]/3: the
        // mem-initializer-id may denote the base via a TEMPLATE
        // PARAMETER; within the instance that parameter denotes its
        // bound argument.  Consult the active template map first --
        // scope-based resolution of the parameter fails when the class
        // is completed from a re-elaboration context ([temp.point]).
        if(!member_name.is_qualified() && !has_template_args)
        {
          const std::string want = id2string(member_name.get_base_name());
          bool matched_via_map = false;
          for(const auto &te : template_map.type_map)
          {
            const std::string key = id2string(te.first);
            const auto pos = key.rfind("::");
            if(
              (pos != std::string::npos ? key.substr(pos + 2) : key) == want &&
              te.second.id() == ID_struct_tag &&
              to_struct_tag_type(te.second).get_identifier() ==
                to_struct_tag_type(b.type()).get_identifier())
            {
              matched_via_map = true;
              break;
            }
          }
          if(matched_via_map)
          {
            final_initializers.move_to_sub(initializer);
            found = true;
            break;
          }
        }

        typecheck_type(member_type);

        if(member_type.id() != ID_struct_tag)
          break;

        if(
          to_struct_tag_type(b.type()).get_identifier() ==
          to_struct_tag_type(member_type).get_identifier())
        {
          final_initializers.move_to_sub(initializer);
          found=true;
          break;
        }
      }

      // Call the parent default constructor
      if(!found)
      {
        const cpp_namet cppname(ctor_name);

        codet mem_init(ID_member_initializer);
        mem_init.set(ID_member, cppname);
        // Record the specific base subobject's type so that
        // `typecheck_member_initializer` can disambiguate among
        // base constructors that share an unqualified `base_name`
        // (e.g., a class deriving from two specializations of the
        // same template — `_Hashtable_ebo_helper<0, _Hash>` and
        // `_Hashtable_ebo_helper<1, _Equal>` — both produce
        // candidates printed as `ebo(struct ebo *)`).  The
        // resolve() call sees only the unqualified `ctor_name`
        // and would fail with "symbol 'X' does not uniquely
        // resolve" otherwise.
        mem_init.add("#base_type") = b.type();
        final_initializers.move_to_sub(mem_init);
      }
    }
    if(pending_restore.has_value())
      final_initializers.move_to_sub(*pending_restore);
  }

  // A base without virtual bases has installed its own vtables (it does
  // not distinguish complete-object and base-object construction): the
  // complete object's are installed again, now that all bases are
  // constructed -- from here on, N5008 [class.cdtor]/4 holds for the
  // members' initialization and the constructor body.
  if(has_virtual_bases)
  {
    codet vptrs = install_vptrs();
    final_initializers.move_to_sub(vptrs);
  }

  // N5008 [class.base.init]/9.1.1: in a union's constructor, a variant
  // member with a default member initializer is initialized from it only
  // when no other variant member is designated by a mem-initializer-id
  bool union_member_designated = false;
  if(struct_union_type.id() == ID_union)
  {
    for(const auto &initializer : initializers.get_sub())
    {
      if(initializer.get(ID_member) != ID_cpp_name)
        continue;
      const irep_idt designated =
        to_cpp_name(initializer.find(ID_member)).get_base_name();
      for(const auto &c : components)
      {
        if(c.get_base_name() == designated && c.type().id() != ID_code)
          union_member_designated = true;
      }
    }
  }

  // Then, we add the member initializers
  for(const auto &c : components)
  {
    // Take care of virtual tables
    if(c.get_bool(ID_is_vtptr))
    {
      // a class with virtual bases installed them above
      if(has_virtual_bases)
        continue;
      // the vtable of the most derived class sharing this pointer
      const symbolt *class_symbol;
      if(lookup(struct_union_type.get(ID_name), class_symbol))
        continue;
      exprt address = vtable_pointer_value(*class_symbol, c);
      if(address.is_nil())
        continue;
      CHECK_RETURN(address.type() == c.type());

      already_typechecked_exprt::make_already_typechecked(address);

      exprt ptrmember(ID_ptrmember);
      ptrmember.set(ID_component_name, c.get_name());
      ptrmember.operands().push_back(exprt("cpp-this"));

      code_frontend_assignt assign(ptrmember, address);
      final_initializers.move_to_sub(assign);
      continue;
    }

    if(
      c.get_bool(ID_from_base) || c.type().id() == ID_code ||
      c.get_bool(ID_is_type) || c.get_bool(ID_is_static) || c.get_is_padding())
    {
      continue;
    }

    const irep_idt &mem_name = c.get_base_name();

    // Check if the initialization list of the constructor
    // explicitly initializes the data member
    bool found=false;
    for(auto &initializer : initializers.get_sub())
    {
      if(initializer.get(ID_member)!=ID_cpp_name)
        continue;
      cpp_namet &member_name=(cpp_namet&) initializer.add(ID_member);

      if(member_name.has_template_args())
        continue; // base-type initializer

      irep_idt base_name=member_name.get_base_name();

      if(mem_name==base_name)
      {
        final_initializers.move_to_sub(initializer);
        found=true;
        break;
      }

      // [class.union.anon]: an initializer naming a member of this anonymous
      // union/struct component initializes that subobject; route it to the
      // body (typecheck_member_initializer builds the access through the
      // unnamed subobject).  An anonymous STRUCT may have several of its
      // members named (`cap(nullptr), alloc(a)' for libc++ 21's
      // _LIBCPP_COMPRESSED_PAIR); route every one of them, not just the
      // first.
      if(
        c.get_anonymous() &&
        (c.type().id() == ID_union_tag || c.type().id() == ID_struct_tag))
      {
        const namespacet ns(symbol_table);
        if(has_component_rec(c.type(), base_name, ns))
        {
          final_initializers.move_to_sub(initializer);
          found = true;
          if(c.type().id() == ID_union_tag)
            break;
        }
      }
    }

    // If the data member is a reference, it must be explicitly
    // initialized. In template classes, the default constructor
    // is implicitly deleted when a member is a reference.
    // Don't throw — just skip the default initialization.
    if(
      !found && c.type().id() == ID_pointer &&
      c.type().get_bool(ID_C_reference))
    {
      continue;
    }

    // A class/array member whose type has a default member initializer
    // (NSDMI) has a non-trivial default constructor ([class.default.ctor]/3)
    // even when it is otherwise a POD-like aggregate, so it must be
    // default-constructed for its NSDMIs to take effect.
    bool member_type_has_nsdmi = false;
    {
      typet base_type = c.type();
      while(base_type.id() == ID_array)
        base_type = to_array_type(base_type).element_type();
      if(base_type.id() == ID_struct_tag)
      {
        // [temp.inst]/2 + [class.default.ctor]/3: the member's type must be
        // complete to determine whether its default construction is
        // non-trivial (NSDMIs / a non-trivial default constructor).  A
        // class-template-instance member may still be incomplete here because
        // its elaboration was deferred -- notably the primary-template
        // fallback selected after a conditional-SFINAE partial specialization
        // was rejected (e.g. `cref<int,int*>` once
        // `void_t<decltype(false ? a : b)>` removes the specialization, the
        // libstdc++ common_reference shape).  A cleanly-matched member (e.g.
        // the partial specialization `cref<int,int>`) is already complete
        // here, so the two would otherwise be treated inconsistently and the
        // incomplete member's NSDMIs would be silently dropped from the
        // constructor.  Elaborate it first so its NSDMIs are visible; an
        // elaboration failure is non-fatal (the member is left as-is).
        try
        {
          elaborate_class_template(base_type);
        }
        catch(...)
        {
        }
        const struct_typet &member_struct =
          follow_tag(to_struct_tag_type(base_type));
        for(const auto &mc : member_struct.components())
        {
          if(
            !mc.get_bool(ID_is_static) && !mc.get_bool(ID_is_type) &&
            mc.type().id() != ID_code &&
            mc.find(ID_C_default_value).is_not_nil())
          {
            member_type_has_nsdmi = true;
            break;
          }
        }
      }
    }

    // If the data member is not POD (or has a non-trivial default
    // constructor because its type has a default member initializer) and is
    // not explicitly initialized, then its default constructor is called.
    //
    // N5008 [class.base.init]/9: a non-static data member that has a default
    // member initializer and is not named by a mem-initializer-id is
    // initialized *from that default member initializer*, not
    // default-constructed.  Such a member is handled by the block below (which
    // forwards the initializer to the member's constructor), so it must be
    // excluded here -- otherwise a class-typed member with a braced default
    // member initializer but no default constructor (e.g. `pair stored{-1, 7}`
    // where `pair` has only `pair(int, int)`) would additionally get a
    // default-construction member-initializer and fail with "found no match".
    // N5008 [class.base.init]/9.2: a variant member -- a member of this
    // union -- that is not designated and has no (applicable) default
    // member initializer is not initialized at all, so a union constructor
    // naming one member does not default-construct the others (libstdc++'s
    // vector::_Temporary_value::_Storage and optional's _Storage, whose
    // class-type member may have no default constructor).
    if(!found && struct_union_type.id() == ID_union)
    {
      if(!union_member_designated && c.find(ID_C_default_value).is_not_nil())
      {
        cpp_namet cppname(mem_name);
        codet mem_init(ID_member_initializer);
        mem_init.set(ID_member, cppname);
        mem_init.add_to_operands(
          static_cast<const exprt &>(c.find(ID_C_default_value)));
        final_initializers.move_to_sub(mem_init);
      }
      continue;
    }

    if(
      !found && (!cpp_is_pod(c.type()) || member_type_has_nsdmi) &&
      c.find(ID_C_default_value).is_nil())
    {
      cpp_namet cppname(mem_name);

      codet mem_init(ID_member_initializer);
      mem_init.set(ID_member, cppname);
      final_initializers.move_to_sub(mem_init);
    }

    // C++11: apply default member initializer if not explicitly initialized
    if(!found && c.find(ID_C_default_value).is_not_nil())
    {
      const exprt &default_val =
        static_cast<const exprt &>(c.find(ID_C_default_value));
      cpp_namet cppname(mem_name);

      codet mem_init(ID_member_initializer);
      mem_init.set(ID_member, cppname);
      mem_init.add_to_operands(default_val);
      final_initializers.move_to_sub(mem_init);
    }
  }

  initializers.swap(final_initializers);
}

/// \par parameters: typechecked compound symbol
/// \return return true if a copy constructor is found
bool cpp_typecheckt::find_cpctor(const symbolt &symbol) const
{
  for(const auto &component : to_struct_union_type(symbol.type).components())
  {
    // Skip non-ctor
    if(component.type().id()!=ID_code ||
       to_code_type(component.type()).return_type().id() !=ID_constructor)
      continue;

    // Skip inherited constructor
    if(component.get_bool(ID_from_base))
      continue;

    const code_typet &code_type=to_code_type(component.type());

    const code_typet::parameterst &parameters=code_type.parameters();

    // First parameter is the 'this' pointer. Therefore, copy
    // constructors have at least two parameters
    if(parameters.size() < 2)
      continue;

    const code_typet::parametert &parameter1=parameters[1];

    const typet &parameter1_type=parameter1.type();

    if(!is_reference(parameter1_type))
      continue;

    // [class.copy.ctor] p1: A copy constructor has a first parameter of
    // type X&, const X&, volatile X&, or const volatile X&.
    // Rvalue references (X&&) are move constructors, not copy constructors.
    if(is_rvalue_reference(parameter1_type))
      continue;

    if(
      to_reference_type(parameter1_type).base_type().get(ID_identifier) !=
      symbol.name)
    {
      continue;
    }

    bool defargs=true;
    for(std::size_t i=2; i<parameters.size(); i++)
    {
      if(parameters[i].default_value().is_nil())
      {
        defargs=false;
        break;
      }
    }

    if(defargs)
      return true;
  }

  return false;
}

/// Whether a constructor template of \p class_type can be called with
/// \p argument_count arguments: it has at most that many parameters without
/// a default argument, and at least that many parameters or a parameter
/// pack ([over.match.viable]/2).  (Unknown shapes count as callable.)
bool cpp_typecheckt::has_constructor_template_for_arguments(
  const struct_tag_typet &class_type,
  std::size_t argument_count)
{
  const irep_idt &class_id = class_type.get_identifier();
  const auto scope_it = cpp_scopes.id_map.find(class_id);
  if(scope_it == cpp_scopes.id_map.end())
    return true;
  const symbolt &class_symbol = lookup(class_id);
  const auto templates = static_cast<cpp_scopet &>(*scope_it->second)
                           .lookup(
                             class_symbol.base_name,
                             cpp_scopet::SCOPE_ONLY,
                             cpp_idt::id_classt::TEMPLATE);
  for(const auto *id_ptr : templates)
  {
    const symbolt *tmpl = symbol_table.lookup(id_ptr->identifier);
    if(tmpl == nullptr || tmpl->type.id() != ID_cpp_declaration)
      return true;
    const cpp_declarationt &decl = to_cpp_declaration(tmpl->type);
    if(decl.declarators().empty())
      return true;
    // [over.match.list]/1: an explicit constructor selected in
    // copy-list-initialization makes it ill-formed; as for the constructors
    // that are no templates (brace_init_is_viable), it is no candidate here.
    // libstdc++'s `template <typename _Alloc, ...> explicit stack(const
    // _Alloc &)' made stack's move constructor viable for `{true}', and the
    // mem-initializer `record_events({true})' of a std::stack<bool>
    // ambiguous with stack(deque &&) (CBMC's own goto_symex_state.cpp,
    // dog-fooding).
    if(
      decl.member_spec().is_explicit() &&
      decl.member_spec().find(ID_C_explicit_condition).is_nil())
    {
      continue;
    }
    const irept &params = decl.declarators().front().type().find(ID_parameters);
    std::size_t required = 0;
    std::size_t total = 0;
    bool variadic = false;
    for(const auto &p : params.get_sub())
    {
      if(p.id() == ID_ellipsis)
        variadic = true;
      if(p.id() != ID_cpp_declaration)
        continue;
      const cpp_declarationt &pd = to_cpp_declaration(p);
      if(pd.declarators().empty())
        continue;
      const cpp_declaratort &pdecl = pd.declarators().front();
      ++total;
      if(pdecl.get_bool(ID_ellipsis) || pdecl.type().get_bool(ID_ellipsis))
        variadic = true;
      else if(pdecl.value().is_nil())
        ++required;
    }
    if(required <= argument_count && (variadic || argument_count <= total))
      return true;
  }
  return false;
}

bool cpp_typecheckt::constructs_from(
  const struct_tag_typet &class_type,
  const exprt::operandst &arguments,
  const source_locationt &source_location)
{
  try
  {
    sfinae_contextt sfinae_guard{*this};
    // a probe, whose construction is thrown away: it odr-uses nothing
    // ([basic.def.odr]/4), so the definition of the constructor it selects
    // is not instantiated ([temp.inst]/11).  Instantiating it made
    // `json_arrayt{a, b}' fail in the body of json_arrayt's two-iterator
    // constructor template, which the probe of the move constructor's
    // argument {a, b} selected (CBMC's own unit tests, dog-fooding).
    unevaluated_operandt unevaluated{*this};
    odr_use_transactiont odr_uses{*this};
    exprt temporary;
    new_temporary(source_location, class_type, arguments, temporary);
    return true;
  }
  catch(...)
  {
    return false;
  }
}

/// Whether \p symbol has a (user-declared) move constructor: a constructor
/// whose first parameter is `X &&` (possibly cv-qualified) and whose other
/// parameters have default arguments ([class.copy.ctor]/2)
bool cpp_typecheckt::find_mvctor(const symbolt &symbol) const
{
  for(const auto &component : to_struct_union_type(symbol.type).components())
  {
    if(
      component.type().id() != ID_code ||
      to_code_type(component.type()).return_type().id() != ID_constructor ||
      component.get_bool(ID_from_base))
    {
      continue;
    }
    const code_typet::parameterst &parameters =
      to_code_type(component.type()).parameters();
    if(parameters.size() < 2 || !is_rvalue_reference(parameters[1].type()))
      continue;
    if(
      to_reference_type(parameters[1].type()).base_type().get(ID_identifier) !=
      symbol.name)
    {
      continue;
    }
    bool defargs = true;
    for(std::size_t i = 2; i < parameters.size(); i++)
      if(parameters[i].default_value().is_nil())
        defargs = false;
    if(defargs)
      return true;
  }
  return false;
}

/// Turn the `const X &` parameter of an implicit copy constructor or copy
/// assignment operator declarator (default_cpctor, default_assignop) into
/// the `X &&` of the corresponding move operation
void cpp_typecheckt::make_move_parameter(cpp_declaratort &declarator)
{
  irept &parameters = declarator.type().add(ID_parameters);
  PRECONDITION(!parameters.get_sub().empty());
  cpp_declarationt &parameter =
    static_cast<cpp_declarationt &>(parameters.get_sub().back());
  auto &sub = to_type_with_subtypes(parameter.type()).subtypes();
  sub.erase(
    std::remove_if(
      sub.begin(),
      sub.end(),
      [](const typet &t) { return t.id() == ID_const; }),
    sub.end());
  PRECONDITION(!parameter.declarators().empty());
  parameter.declarators().front().type().set(ID_C_rvalue_reference, true);
  declarator.type().set("#is_implicit_move", true);
}

bool cpp_typecheckt::find_assignop(const symbolt &symbol) const
{
  const struct_union_typet &struct_type = to_struct_union_type(symbol.type);
  const struct_union_typet::componentst &components = struct_type.components();

  for(const auto &component : components)
  {
    if(component.get_base_name() != "operator=")
      continue;

    if(component.get_bool(ID_is_static))
      continue;

    if(component.get_bool(ID_from_base))
       continue;

    const code_typet &code_type=to_code_type(component.type());

    const code_typet::parameterst &args=code_type.parameters();

    if(args.size()!=2)
      continue;

    const code_typet::parametert &arg1=args[1];

    const typet &arg1_type=arg1.type();

    if(!is_reference(arg1_type))
      continue;

    if(
      to_reference_type(arg1_type).base_type().get(ID_identifier) !=
      symbol.name)
      continue;

    return true;
  }

  return false;
}
