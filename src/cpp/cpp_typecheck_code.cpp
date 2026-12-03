/*******************************************************************\

Module: C++ Language Type Checking

Author: Daniel Kroening, kroening@cs.cmu.edu

\*******************************************************************/

/// \file
/// C++ Language Type Checking

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/expr_util.h>
#include <util/pointer_expr.h>
#include <util/simplify_expr.h>
#include <util/source_location.h>
#include <util/std_code.h>
#include <util/std_types.h>
#include <util/string_constant.h>
#include <util/symbol_table_base.h>

#include <goto-programs/goto_instruction_code.h>

#include <ansi-c/anonymous_member.h>

#include "cpp_constexpr_eval.h"
#include "cpp_convert_type.h"
#include "cpp_declarator_converter.h"
#include "cpp_exception_id.h"
#include "cpp_sfinae_context.h"
#include "cpp_typecheck.h"
#include "cpp_typecheck_fargs.h"
#include "cpp_util.h"
#include "itanium_abi_cpp_zero_initializer.h"

#include <algorithm>

/// N5008 [stmt.return]/2 + [dcl.init.list]/3.4 + [dcl.init.aggr]: decide
/// whether a braced-init-list return operand aggregate-initializes the
/// (class) return type, and if so build the initialization.
/// \param return_type: the function's return type (a struct_tag)
/// \param init_list: the braced-init-list operand (typechecked in place)
/// \return the value initializing the result object, or nullopt when the
///   return type is not an aggregate for this list (then the constructor
///   paths in typecheck_return apply)
std::optional<exprt> cpp_typecheckt::braced_return_aggregate_value(
  const typet &return_type,
  exprt &init_list)
{
  elaborate_class_template(return_type);
  const struct_typet &struct_type = follow_tag(to_struct_tag_type(return_type));

  // [dcl.init.aggr]/1: an aggregate has no user-declared (before C++20:
  // user-provided) constructor, see constructor_prevents_aggregate;
  // template and inherited constructors are recorded as struct flags.
  if(
    struct_type.get_bool("has_template_constructor") ||
    struct_type.get_bool("has_inherited_constructor"))
  {
    return {};
  }
  for(const auto &c : struct_type.components())
  {
    if(c.type().id() != ID_code || c.get_bool(ID_from_base))
      continue;
    if(to_code_type(c.type()).return_type().id() != ID_constructor)
      continue;
    if(!constructor_prevents_aggregate(c))
      continue;
    return {};
  }

  // [dcl.init.aggr]/3.1: a designated-initializer-list names the elements
  // it initializes, the others are initialized from their default member
  // initializers or value-initialized (/5).  The element-wise assignment
  // below is positional (it converted `.e = v' as a whole to the first
  // member's type); aggregate_member_initialization pairs the designators
  // with the members and constructs the class-type members in place.
  if(struct_type.bases().empty())
  {
    const bool designated = std::any_of(
      init_list.operands().begin(),
      init_list.operands().end(),
      [](const exprt &op)
      {
        const exprt &element =
          op.id() == ID_already_typechecked ? to_unary_expr(op).op() : op;
        return element.id() == ID_designated_initializer;
      });
    if(designated)
    {
      const exprt::operandst ops = init_list.operands();
      const struct_typet struct_copy = struct_type;
      exprt new_object{ID_new_object, return_type};
      new_object.set(ID_C_lvalue, true);
      new_object.add_source_location() = init_list.source_location();
      code_blockt block;
      aggregate_member_initialization(
        new_object, struct_copy, ops, init_list.source_location(), block);
      side_effect_exprt temporary{
        ID_temporary_object, return_type, init_list.source_location()};
      temporary.set(ID_mode, ID_cpp);
      temporary.set(ID_C_lvalue, true);
      temporary.add(ID_initializer) = std::move(block);
      return std::move(temporary);
    }
  }

  for(auto &op : init_list.operands())
    typecheck_expr(op);

  // [dcl.init.list]/3.2: a single element of the same class (or one
  // derived from it) initializes the object from that element -- the
  // copy/move path, not aggregate element-wise initialization.
  if(init_list.operands().size() == 1)
  {
    const typet &op_t = init_list.operands().front().type();
    if(
      op_t.id() == ID_struct_tag &&
      (to_struct_tag_type(op_t).get_identifier() ==
         to_struct_tag_type(return_type).get_identifier() ||
       subtype_typecast(follow_tag(to_struct_tag_type(op_t)), struct_type)))
    {
      return {};
    }
  }

  if(!struct_type.bases().empty())
  {
    // C++17 aggregates with base classes: cpp_constructor's aggregate
    // machinery assembles base-subobject plus member initialization.
    exprt::operandst ctor_args;
    for(auto &op : init_list.operands())
      ctor_args.push_back(already_typechecked_exprt{op});
    exprt temporary;
    new_temporary(
      init_list.source_location(), return_type, ctor_args, temporary);
    return temporary;
  }

  // Bases-free aggregate: [dcl.init.aggr]/3 -- each element of the list
  // copy-initializes the corresponding member, in declaration order.  The
  // value starts out all-zero so that the layout's padding components are
  // present (zero_struct_value).
  auto result_opt = zero_struct_value(return_type, init_list.source_location());
  if(!result_opt.has_value())
    return {};
  struct_exprt &result = *result_opt;
  const auto &ops = init_list.operands();
  std::size_t idx = 0;
  for(const auto &c : struct_type.components())
  {
    // Padding and non-data components are not aggregate elements
    // ([dcl.init.aggr]/2, [class.mem]).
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
      if(is_reference(c.type()))
        reference_initializer(val, to_reference_type(c.type()));
      else
        implicit_typecast(val, c.type());
      set_struct_member_value(result, struct_type, c, std::move(val));
    }
    else
    {
      // Fewer initializers than elements ([dcl.init.aggr]/5 would
      // value-initialize the rest); decline and let the constructor
      // paths diagnose, matching convert_initializer's behaviour.
      return {};
    }
  }
  if(idx < ops.size())
    return {}; // more initializers than elements: ill-formed here
  already_typechecked_exprt::make_already_typechecked(result);
  return std::move(result);
}

void cpp_typecheckt::typecheck_return(code_frontend_returnt &code)
{
  // N5008 [dcl.spec.auto.general]/4: in a function declared with a
  // placeholder return type (`auto', `auto *', `const auto &',
  // `decltype(auto)'; lambdas without a trailing return type) every
  // non-discarded return statement takes part in the deduction, which also
  // converts the operand ([dcl.type.auto.deduct]/2.1, deduce_return_type).
  if(has_auto(declared_return_type))
  {
    deduce_return_type(code);
    return;
  }

  // [dcl.init.list] p3: For non-aggregate class types, brace-init
  // calls a constructor. Unwrap single-element initializer_lists
  // so the base class typecheck handles the conversion through
  // the normal constructor call path (which correctly handles
  // rvalue references for move constructors).
  //
  // Exception: if the return type has a *viable* initializer-list
  // constructor for the braced-init-list ([over.match.list]/1 phase
  // 1.1, e.g. `return {s};` for std::vector<std::string>), the whole
  // list must be passed as a single std::initializer_list argument
  // rather than unwrapped to its element.  Build that argument and
  // construct the returned temporary explicitly.
  if(
    code.has_return_value() &&
    code.return_value().id() == ID_initializer_list &&
    (return_type.id() == ID_struct_tag || return_type.id() == ID_union_tag) &&
    !cpp_is_pod(return_type) &&
    has_viable_init_list_constructor(return_type, code.return_value()))
  {
    auto il_val = build_init_list_argument(return_type, code.return_value());
    if(il_val.has_value())
    {
      already_typechecked_exprt::make_already_typechecked(*il_val);
      exprt::operandst ctor_args;
      ctor_args.push_back(std::move(*il_val));
      exprt temporary;
      new_temporary(
        code.return_value().source_location(),
        return_type,
        ctor_args,
        temporary);
      code.return_value() = std::move(temporary);
    }
  }
  else if(
    code.has_return_value() &&
    code.return_value().id() == ID_initializer_list &&
    !code.return_value().operands().empty() &&
    return_type.id() == ID_struct_tag && !cpp_is_pod(return_type))
  {
    // N5008 [stmt.return]/2 + [dcl.init.list]/3.4: a braced-init-list
    // operand copy-list-initializes the result object; when the return
    // type is an AGGREGATE this is aggregate initialization
    // ([dcl.init.aggr]) -- the list's elements initialize the class's
    // elements -- not a constructor call.  Without this branch the
    // single-element unwrap below rerouted `return {r};` to constructor
    // overload resolution, which only sees the implicit default/copy
    // constructor and fails ("found no match") whenever the aggregate
    // has a non-POD member.  When the return type is NOT an aggregate
    // (or the list is a [dcl.init.list]/3.2 same-class single element),
    // the helper declines and the pre-existing paths below run.
    auto aggregate_value =
      braced_return_aggregate_value(return_type, code.return_value());
    if(aggregate_value.has_value())
      code.return_value() = std::move(*aggregate_value);
  }
  // (not `else': the aggregate helper may have declined)
  if(
    code.has_return_value() &&
    code.return_value().id() == ID_initializer_list &&
    code.return_value().operands().size() == 1 &&
    (return_type.id() == ID_struct_tag || return_type.id() == ID_union_tag) &&
    !cpp_is_pod(return_type))
  {
    code.return_value() = code.return_value().operands().front();
    // N5008 [dcl.init.list]/3.7, [over.match.list]: a single element that
    // is itself a braced-init-list (`return {{b, e}}' for an optional<chk>)
    // is the argument of the selected constructor, list-initializing its
    // parameter ([over.ics.list]); construct the result object by that
    // constructor here, as the multi-element case does -- the base
    // type-checker's implicit_typecast knows no conversion from a list.
    if(code.return_value().id() == ID_initializer_list)
    {
      // [over.best.ics.general]/4.5: the copy and move constructors' `X &' / `X
      // &&' parameter is not reached by a user-defined conversion from that
      // single inner list (as for `T x{{...}}', do_initializer)
      if(return_type.id() == ID_struct_tag)
      {
        code.return_value().set(
          ID_C_no_user_defined_conversion_to,
          to_struct_tag_type(return_type).get_identifier());
      }
      exprt temporary;
      new_temporary(
        code.return_value().source_location(),
        return_type,
        exprt::operandst{code.return_value()},
        temporary);
      code.return_value() = std::move(temporary);
    }
  }

  // Per [stmt.return]/2 (C++11): `return { a, b, ... };` in a function
  // whose return type is a class type constructs a temporary of the
  // return type using list-initialization with the braced-init-list
  // and returns that temporary.  For multi-element braced returns
  // to non-POD class types, CBMC's `implicit_typecast` has no
  // conversion from `initializer_list` to the class type and emits
  // "invalid implicit conversion from 'irep(\"(\\\"\\\")\")' to 'struct T'".
  // Construct the temporary explicitly via `new_temporary` (which
  // wraps `cpp_constructor`, performing [over.match.list] overload
  // resolution) before the base typecheck runs.
  if(
    code.has_return_value() &&
    code.return_value().id() == ID_initializer_list &&
    code.return_value().operands().size() > 1 &&
    (return_type.id() == ID_struct_tag || return_type.id() == ID_union_tag) &&
    !cpp_is_pod(return_type))
  {
    // the elements are type-checked here; mark them so: cpp_constructor
    // would type-check a resolved call again and re-bind its converted
    // arguments (`return {link(m, std::move(lib)), true};' into a
    // std::pair: "invalid implicit conversion from 'struct model &' to
    // 'struct model &&'"; CBMC's own link_to_library.cpp, dog-fooding)
    exprt::operandst ctor_args;
    for(auto &op : code.return_value().operands())
    {
      exprt arg = op;
      typecheck_expr(arg);
      ctor_args.push_back(already_typechecked_exprt{std::move(arg)});
    }
    exprt temporary;
    new_temporary(
      code.return_value().source_location(), return_type, ctor_args, temporary);
    code.return_value() = std::move(temporary);
  }

  // N5008 [stmt.return]/2: the operand initializes the function call's
  // result object by copy-initialization.  For non-POD class types,
  // materialize the returned temporary by a constructor call chosen by
  // overload resolution against the operand's VALUE CATEGORY: an lvalue
  // operand selects the copy constructor, an rvalue the move constructor
  // ([over.match.viable], [over.ics.ref]).  This must happen BEFORE the
  // base type-checker's implicit_typecast: computing the conversion
  // sequence performs the lvalue-to-rvalue conversion ([conv.lval]) and
  // strips the operand's lvalue marking, after which constructor
  // selection would see every operand as an rvalue and mis-select the
  // MOVE constructor -- for self-referential classes (the small-string
  // optimization) the move then steals a pointer into a bitwise
  // temporary copy of the source.
  if(
    code.has_return_value() && !is_reference(return_type) &&
    !cpp_is_pod(return_type) &&
    (return_type.id() == ID_struct_tag || return_type.id() == ID_union_tag))
  {
    // N5008 [stmt.return]/2 + [dcl.init.list]/3.5: `return {};` for a
    // class return type VALUE-INITIALIZES the result object -- the
    // default constructor is called.  Passing the empty
    // braced-init-list on as a constructor argument instead would run
    // overload resolution over the CONVERTING constructor templates
    // (e.g. std::optional's `optional(_Up&&)` with its _Requires
    // SFINAE default argument), where the untyped braced-init-list
    // produces "missing type in template argument" and wrong
    // semantics.
    if(
      code.return_value().id() == ID_initializer_list &&
      code.return_value().operands().empty())
    {
      exprt temporary;
      new_temporary(
        code.return_value().source_location(),
        return_type,
        exprt::operandst{},
        temporary);
      code.return_value().swap(temporary);
    }

    typecheck_expr(code.return_value());

    // N5008 [stmt.return]/2 + [dcl.init.general]/16.6.3: the result
    // object is copy-initialized from the operand, which considers the
    // class's CONVERTING constructors.  A temporary / call result whose
    // type is a DIFFERENT class still needs that constructor call --
    // returning unique_ptr<const Derived> as unique_ptr<const Base>
    // ([unique.ptr.single.ctor]/19; src/util/timestamper.cpp's factory).
    // Such operands are otherwise skipped below (already temporaries) and
    // fall through to implicit_typecast, which knows no user-defined
    // conversion.
    bool converting_temporary = false;
    if(
      code.return_value().id() == ID_temporary_object ||
      code.return_value().id() == ID_side_effect)
    {
      typet op_t = code.return_value().type();
      if(is_reference(op_t))
        op_t = to_reference_type(op_t).base_type();
      converting_temporary = op_t.id() == ID_struct_tag &&
                             to_struct_tag_type(op_t).get_identifier() !=
                               to_struct_tag_type(return_type).get_identifier();
    }
    if(converting_temporary)
    {
      exprt temporary;
      new_temporary(
        code.return_value().source_location(),
        return_type,
        already_typechecked_exprt{code.return_value()},
        temporary);
      code.return_value().swap(temporary);
    }
    else if(
      code.return_value().id() != ID_temporary_object &&
      code.return_value().id() != ID_side_effect)
    {
      // Check that the destructor symbol exists for the return type (a class,
      // which may be a union).
      const struct_union_typet &struct_type =
        follow_tag(to_struct_or_union_tag_type(return_type));
      bool has_dtor = false;
      for(const auto &c : struct_type.components())
      {
        if(
          c.type().id() == ID_code &&
          to_code_type(c.type()).return_type().id() == ID_destructor)
        {
          const symbolt *dtor_sym;
          has_dtor = !lookup(c.get_name(), dtor_sym);
          break;
        }
      }
      if(has_dtor)
      {
        // N5008 [expr.prim.id.unqual]/12, 15 (implicit move): when the operand
        // is a (possibly parenthesized) id-expression naming a non-volatile
        // object with automatic storage duration declared in the body or
        // parameter list of the function, overload resolution to select the
        // constructor is first performed treating the operand as an rvalue --
        // the MOVE constructor is selected if one exists.  Any other operand (a
        // global, a class member, the referent of a reference parameter) is an
        // lvalue and selects the COPY constructor; treating those as rvalues
        // would move from an object the function does not own.
        exprt operand = code.return_value();
        if(operand.id() == ID_symbol)
        {
          const symbolt &operand_symbol =
            lookup(to_symbol_expr(operand).get_identifier());
          if(
            !operand_symbol.is_static_lifetime && operand_symbol.is_lvalue &&
            operand.type().get_bool(ID_C_volatile) == false)
          {
            // treated as an rvalue -- an xvalue denoting the object itself,
            // `*static_cast<T &&>(&x)' ([expr.type]/1): the constructor's
            // reference parameter binds to x.  (Dropping the lvalue mark
            // instead made the binding materialize a bitwise copy of x as
            // a temporary, which was then destroyed without having been
            // constructed.)
            pointer_typet rvalue_reference = pointer_type(operand.type());
            rvalue_reference.set(ID_C_reference, true);
            rvalue_reference.set(ID_C_rvalue_reference, true);
            exprt address = address_of_exprt{operand};
            address.type() = rvalue_reference;
            dereference_exprt xvalue{address, operand.type()};
            xvalue.set(ID_C_implicit, true);
            // a glvalue ([basic.lval]/1); the rvalue-reference pointer
            // makes it an xvalue
            xvalue.set(ID_C_lvalue, true);
            operand = std::move(xvalue);
          }
        }

        exprt temporary;
        new_temporary(
          code.return_value().source_location(),
          return_type,
          already_typechecked_exprt{operand},
          temporary);
        code.return_value().swap(temporary);
      }
    }

    // The operand is now fully type-checked (and possibly wrapped);
    // keep the base type-checker from re-type-checking it.
    already_typechecked_exprt::make_already_typechecked(code.return_value());
  }

  c_typecheck_baset::typecheck_return(code);
}

void cpp_typecheckt::typecheck_code(codet &code)
{
  if(cpp_parse_tree.has_msc_if_exists_initializer)
    expand_msc_if_exists_initializers(code);

  const irep_idt &statement = code.get_statement();

  if(statement == "contract_assert")
  {
    // N5008 [stmt.contract.assert]/2: the predicate is the
    // conditional-expression contextually converted to bool
    exprt predicate = code.op0();
    typecheck_expr(predicate);
    implicit_typecast_bool(predicate);
    code = contract_check(predicate, "contract_assert", code.source_location());
    return;
  }
  else if(statement == "co_return")
  {
    // coroutines are not supported (convert_function); the operand is
    // evaluated
    coroutine_seen = true;
    if(code.operands().size() == 1)
    {
      exprt operand = code.op0();
      if(operand.id() != ID_initializer_list)
        typecheck_expr(operand);
      code_expressiont evaluate{std::move(operand)};
      evaluate.add_source_location() = code.source_location();
      code.swap(evaluate);
      if(code.op0().id() == ID_initializer_list)
        code = code_skipt{};
    }
    else
      code = code_skipt{};
    return;
  }
  else if(statement == ID_try_catch)
  {
    code.type() = empty_typet();
    typecheck_try_catch(code);
  }
  else if(statement == ID_member_initializer)
  {
    code.type() = empty_typet();
    // add_constructor_unwinding builds the destructor call from the
    // initializer as written, and only if a later initialization or the
    // body follows: building it type-checks (and instantiates) the
    // destructor, which [class.base.init]/12 makes potentially invoked
    const codet original = code;
    typecheck_member_initializer(code);
    code.add(ID_C_unwind_destructor) = original;
  }
  else if(statement == ID_msc_if_exists || statement == ID_msc_if_not_exists)
    typecheck_msc_if_exists(code);
  else if(statement == ID_decl_block)
  {
    // type checked already
  }
  else if(statement == "cpp_base_construction_vtables")
    typecheck_base_construction_vtables(code);
  else if(statement == "cpp-using")
  {
    // using declaration in function body
    cpp_usingt cpp_using;
    cpp_using.swap(
      static_cast<cpp_usingt &>(static_cast<irept &>(code.add("cpp_using"))));
    convert(cpp_using);
    code = codet(ID_skip);
  }
  else if(statement == ID_cpp_namespace_spec)
  {
    // namespace alias in block scope: namespace X = Y::Z;
    cpp_namespace_spect ns_spec;
    ns_spec.swap(static_cast<cpp_namespace_spect &>(
      static_cast<irept &>(code.add(ID_namespace))));
    convert(ns_spec);
    code = codet(ID_skip);
  }
  else if(statement == ID_expression)
  {
    if(expression_statement_is_declaration(code))
    {
      typecheck_decl(code);
      return;
    }
    if(
      !code.has_operands() || code.op0().id() != ID_side_effect ||
      to_side_effect_expr(code.op0()).get_statement() != ID_assign)
    {
      c_typecheck_baset::typecheck_code(code);
      return;
    }

    // as an extension, we support indexed access into signed/unsigned
    // bitvectors, typically used with __CPROVER::(un)signedbv<N>
    exprt &expr = code.op0();

    if(expr.operands().size() == 2)
    {
      auto &binary_expr = to_binary_expr(expr);

      if(binary_expr.op0().id() == ID_index)
      {
        exprt array = to_index_expr(binary_expr.op0()).array();
        typecheck_expr(array);

        if(
          array.type().id() == ID_signedbv ||
          array.type().id() == ID_unsignedbv)
        {
          typecheck_expr(binary_expr.op1());
          shl_exprt shl{
            from_integer(1, array.type()),
            to_index_expr(binary_expr.op0()).index()};
          exprt rhs = if_exprt{
            equal_exprt{
              binary_expr.op1(), from_integer(0, binary_expr.op1().type())},
            bitand_exprt{array, bitnot_exprt{shl}},
            bitor_exprt{array, shl}};
          binary_expr.op0() = to_index_expr(binary_expr.op0()).array();
          binary_expr.op1() = rhs;
        }
      }
    }

    c_typecheck_baset::typecheck_code(code);
  }
  else if(statement == ID_static_assert)
  {
    PRECONDITION(code.operands().size() == 1 || code.operands().size() == 2);

    {
      // N5008 [dcl.pre]/13: the condition is a constant expression.
      constant_expression_contextt constant_expression_guard{*this};
      typecheck_expr(code.op0());
    }
    if(code.operands().size() == 2)
      typecheck_expr(code.op1());

    implicit_typecast_bool(code.op0());
    propagate_constants(code.op0(), symbol_table);
    simplify(code.op0(), *this);

    if(code.op0().is_constant() && code.op0() == false_exprt())
    {
      // N5008 [dcl.pre]/13: a failed static_assert makes the program
      // ill-formed -- at block scope exactly as at namespace scope.  A
      // block-scope failure used to become a silent `skip', so a wrong
      // constant evaluation on our side (or a genuinely failing assertion)
      // went unnoticed.  Inside a template instantiation the assertion
      // may be the "no valid specialization" guard of [temp.res.general]
      // /6 (MSVC's std::declval), which is not fatal for the enclosing
      // program: keep the skip there, but say so.
      std::string message;
      if(code.operands().size() == 2 && code.op1().id() == ID_string_constant)
        message = ": " + id2string(to_string_constant(code.op1()).value());
      if(
        sfinae_context_depth > 0 &&
        !failure_outside_immediate_context.has_value())
      {
        failure_outside_immediate_context.emplace(
          code.source_location(), "static assertion failed" + message);
      }
      error().source_location = code.source_location();
      error() << "static assertion failed" << message << eom;
      throw 0;
    }
    if(!code.op0().is_constant())
    {
      // [dcl.pre]/13, see convert(cpp_static_assertt &)
      error().source_location = code.source_location();
      error() << "static_assert condition is not a constant expression" << eom;
      throw 0;
    }
    code = codet{ID_skip};
    return;
  }
  else if(statement == "for_range")
  {
    // Lower range-based for to a regular for loop.
    // for(decl : range) body  →
    // { type var; for(size_t __i=0; __i<N; ++__i) { var=range[__i]; body } }
    code.type() = empty_typet();
    source_locationt loc = code.source_location();

    PRECONDITION(code.operands().size() == 3);
    exprt decl_op = code.op0();
    exprt range_op = code.op1();
    codet body = to_code(code.op2());

    // N5008 [stmt.ranged]/1: the range-based for is equivalent to a BLOCK
    // `{ auto &&__range = ...; for(...) { for-range-declaration = *__begin;
    // statement } }' -- the for-range-declaration lives in its own scope,
    // one per loop.  Without this the loop variable was declared in the
    // enclosing scope: two sequential loops `for(const auto &pair : m1)'
    // `for(const auto &pair : m2)' in one function shared the symbol
    // `<scope>::pair' (the second insert silently failed), the second loop
    // reused the FIRST loop's variable and type, and `pair.second.empty()'
    // resolved against the wrong class (symex_atomic_section.cpp).
    cpp_save_scopet saved_scope(cpp_scopes);
    cpp_scopes.new_block_scope();

    // Type-check the range expression
    typecheck_expr(range_op);

    typet range_type = range_op.type();

    // Convert initializer_list to array for range-based for
    std::optional<codet> arr_init;
    if(
      range_type.id() != ID_array && range_op.id() == ID_initializer_list &&
      !range_op.operands().empty())
    {
      const typet &elem_type = range_op.operands().front().type();
      range_type = array_typet(
        elem_type, from_integer(range_op.operands().size(), size_type()));
      range_op.type() = range_type;
      // Convert initializer_list to array expression for symex
      range_op.id(ID_array);

      // Materialize into a temporary array variable.  Use a per-loop
      // suffix so multiple range-based fors in the same function do
      // not collide on `__range_arr` (see the comment by the
      // class-range path below for details).
      const std::string scope_prefix =
        id2string(cpp_scopes.current_scope().prefix);
      const std::string arr_id = scope_prefix + "__range_arr_" +
                                 id2string(loc.get_line()) + "_" +
                                 id2string(loc.get_column());
      {
        auxiliary_symbolt sym;
        sym.name = arr_id;
        sym.base_name = "__range_arr_" + id2string(loc.get_line()) + "_" +
                        id2string(loc.get_column());
        sym.type = range_type;
        sym.mode = ID_cpp;
        sym.module = module;
        sym.location = loc;
        sym.is_file_local = true;
        sym.is_thread_local = true;
        sym.is_lvalue = true;
        symbol_table.insert(std::move(sym));
      }
      symbol_exprt arr_sym(arr_id, range_type);
      codet assign_arr(ID_assign);
      assign_arr.copy_to_operands(arr_sym);
      assign_arr.copy_to_operands(range_op);
      assign_arr.add_source_location() = loc;
      arr_init = std::move(assign_arr);
      range_op = std::move(arr_sym);
    }

    if(range_type.id() != ID_array)
    {
      // Per N5008 [stmt.ranged]/1.3.2: if the type of `range` is a
      // class type C and lookups in the scope of C find both
      // `begin` and `end`, the desugaring is
      //   auto && __range = for-range-initializer;
      //   auto __begin = __range.begin();
      //   auto __end   = __range.end();
      //   for(; __begin != __end; ++__begin) {
      //     for-range-declaration = *__begin;
      //     statement
      //   }
      // and operator overload resolution handles `!=`, `++` and
      // `*`.  Construct the equivalent code via cpp_name/member
      // expressions and let `typecheck_expr` resolve the overloads.
      if(
        range_type.id() == ID_struct_tag || range_type.id() == ID_struct ||
        range_type.id() == ID_union_tag || range_type.id() == ID_union)
      {
        const std::string scope_prefix =
          id2string(cpp_scopes.current_scope().prefix);

        // Each range-based for in the same function must use unique
        // auxiliary symbol names for `__range`/`__begin`/`__end`.
        // Without a per-loop suffix, the second range-for's
        // `symbol_table.insert` of `<scope>::__for_begin` (etc.)
        // silently fails because the first range-for already
        // inserted a symbol with that name; the second loop then
        // re-uses the FIRST loop's iterator type via
        // `lookup_ref(begin_id)`, causing the iterator
        // dereference and the loop variable `auto`-deduction to
        // bind to the wrong element type.  Concrete symptom on
        // CBMC's own source: `lispirep.cpp::irep2lisp` has two
        // sequential range-fors,
        //   for(const auto &irep : src.get_sub())          // vector<irept>
        //   for(const auto &irep_entry : src.get_named_sub())  // map of pairs
        // The second loop's `auto` was deduced as `irept` (from
        // the first loop's `__for_begin`), surfacing as the
        // spurious diagnostic
        //   symbol 'first' is unknown
        // when the body referenced `irep_entry.first`.  Use the
        // source location's line and column as a unique
        // per-instance suffix.
        const std::string loc_suffix =
          "_" + id2string(loc.get_line()) + "_" + id2string(loc.get_column());

        // Materialise the range into an auxiliary symbol so that
        // `__range.begin()` and `__range.end()` are well-formed
        // expressions (the original `range_op` may be a temporary
        // function-call result that we don't want to evaluate
        // twice).
        const std::string range_id = scope_prefix + "__for_range" + loc_suffix;
        const std::string range_base = "__for_range" + loc_suffix;

        // N5008 [stmt.ranged]/1: `auto &&__range = for-range-
        // initializer` -- a REFERENCE.  Materialising the range BY
        // VALUE iterates a copy, so a mutating loop body
        // (`for(auto &x : r) x = ...;`) silently loses its writes.
        // Bind by reference for an lvalue initializer; keep the copy
        // for prvalues (approximating the lifetime-extended
        // temporary, which no aliasing can observe).
        const bool range_is_lvalue =
          (range_op.get_bool(ID_C_lvalue) &&
           !is_class_prvalue_temporary(range_op)) ||
          range_op.id() == ID_symbol || range_op.id() == ID_member ||
          range_op.id() == ID_index || range_op.id() == ID_dereference;
        typet range_sym_type = range_type;
        if(range_is_lvalue)
        {
          range_sym_type = pointer_type(range_type);
          range_sym_type.set(ID_C_reference, true);
        }
        {
          auxiliary_symbolt sym;
          sym.name = range_id;
          sym.base_name = range_base;
          sym.type = range_sym_type;
          sym.mode = ID_cpp;
          sym.module = module;
          sym.location = loc;
          sym.is_file_local = true;
          sym.is_thread_local = true;
          sym.is_lvalue = true;
          symbol_table.insert(std::move(sym));

          // Register in cpp_scopes so cpp_name lookup finds it.
          cpp_idt &id =
            cpp_scopes.put_into_scope(symbol_table.lookup_ref(range_id));
          id.id_class = cpp_idt::id_classt::SYMBOL;
        }
        symbol_exprt range_sym_expr(range_id, range_sym_type);

        // a declaration ([stmt.ranged]/1), so that goto conversion destroys
        // a range object initialized from a prvalue at the end of the loop
        // ([class.temporary]/6: the temporary bound to __range lives as
        // long as the reference)
        // (declared first, then assigned: a call result initializes the
        // object directly)
        code_frontend_declt range_decl{range_sym_expr};
        range_decl.add_source_location() = loc;
        code_blockt range_init;
        range_init.add(std::move(range_decl));
        std::optional<codet> range_construction;
        if(!range_is_lvalue && range_sym_type.id() == ID_struct_tag)
        {
          // the range object is initialized from the prvalue by the
          // class's constructor (C++17: the prvalue initializes it
          // directly, [dcl.init.general]/16.6.1), not by a bitwise copy of
          // a temporary that is then destroyed
          exprt object = range_sym_expr;
          object.set(ID_C_lvalue, true);
          already_typechecked_exprt::make_already_typechecked(object);
          range_construction =
            cpp_constructor(loc, object, {already_typechecked_exprt{range_op}});
        }
        if(range_construction.has_value())
          range_init.add(std::move(*range_construction));
        else
        {
          codet range_assign(ID_assign);
          range_assign.copy_to_operands(range_sym_expr);
          if(range_is_lvalue)
            range_assign.copy_to_operands(address_of_exprt(range_op));
          else
            range_assign.copy_to_operands(range_op);
          range_assign.add_source_location() = loc;
          range_init.add(std::move(range_assign));
        }

        // Build __range.begin() and __range.end() calls.  The
        // overload resolution + member lookup happens in
        // typecheck_side_effect_function_call →
        // typecheck_function_expr → typecheck_expr_member.  The
        // pattern matches the existing `obj.operator->()`
        // construction in `cpp_typecheck_expr.cpp`: wrap the
        // receiver in `already_typechecked_exprt` so the receiver
        // name isn't re-resolved, and call
        // `typecheck_side_effect_function_call` directly (not
        // `typecheck_expr`).
        // Build __range.begin() and __range.end() calls.  The
        // overload resolution + member lookup happens in
        // typecheck_side_effect_function_call →
        // typecheck_function_expr → typecheck_expr_member.
        // Receiver is a cpp_namet so the typechecker takes the
        // standard name-lookup path (synthesised symbol_exprts
        // miss some annotations the resolver relies on).
        auto build_member_call = [&](const irep_idt &member_base_name)
          -> side_effect_expr_function_callt
        {
          cpp_namet member_name{member_base_name, loc};
          cpp_namet receiver_name{
            symbol_table.lookup_ref(range_id).base_name, loc};

          exprt member_expr(ID_member);
          member_expr.add(ID_component_cpp_name) = member_name;
          member_expr.copy_to_operands(static_cast<const exprt &>(
            static_cast<const irept &>(receiver_name)));

          side_effect_expr_function_callt call(
            std::move(member_expr), {}, uninitialized_typet{}, loc);
          typecheck_side_effect_function_call(call);
          return call;
        };

        // N5008 [stmt.ranged]/1.3.3: otherwise `begin(__range)' and
        // `end(__range)', with begin and end found by argument-dependent
        // lookup only
        auto build_adl_call = [&](const irep_idt &function_base_name)
          -> side_effect_expr_function_callt
        {
          cpp_namet function_name{function_base_name, loc};
          function_name.set_argument_dependent_lookup_only();
          // the argument is type-checked first: argument-dependent lookup
          // needs its type
          exprt range_argument =
            cpp_namet{symbol_table.lookup_ref(range_id).base_name, loc}
              .as_expr();
          typecheck_expr(range_argument);
          side_effect_expr_function_callt call(
            function_name.as_expr(),
            {std::move(range_argument)},
            uninitialized_typet{},
            loc);
          typecheck_side_effect_function_call(call);
          return call;
        };

        // [stmt.ranged]/1.3.2: the member form when searches in the scope of
        // the class ([class.member.lookup], with its bases) for begin and end
        // each find a declaration
        bool member_begin_end = true;
        if(range_type.id() == ID_struct_tag || range_type.id() == ID_union_tag)
        {
          elaborate_class_template(range_type);
          const irep_idt &class_id = to_tag_type(range_type).get_identifier();
          if(cpp_scopes.id_map.find(class_id) != cpp_scopes.id_map.end())
          {
            cpp_scopet &class_scope = cpp_scopes.get_scope(class_id);
            member_begin_end =
              !class_scope.lookup("begin", cpp_scopet::QUALIFIED).empty() &&
              !class_scope.lookup("end", cpp_scopet::QUALIFIED).empty();
          }
        }

        side_effect_expr_function_callt begin_call_se =
          member_begin_end ? build_member_call("begin")
                           : build_adl_call("begin");
        side_effect_expr_function_callt end_call_se =
          member_begin_end ? build_member_call("end") : build_adl_call("end");
        exprt begin_call{std::move(begin_call_se)};
        exprt end_call{std::move(end_call_se)};

        // Iterator types — deduce from the calls' result types.
        const typet iter_type = begin_call.type();

        // Auxiliary symbols for __begin and __end.
        const std::string begin_id = scope_prefix + "__for_begin" + loc_suffix;
        const std::string begin_base = "__for_begin" + loc_suffix;
        {
          auxiliary_symbolt sym;
          sym.name = begin_id;
          sym.base_name = begin_base;
          sym.type = iter_type;
          sym.mode = ID_cpp;
          sym.module = module;
          sym.location = loc;
          sym.is_file_local = true;
          sym.is_thread_local = true;
          sym.is_lvalue = true;
          symbol_table.insert(std::move(sym));
          cpp_idt &id =
            cpp_scopes.put_into_scope(symbol_table.lookup_ref(begin_id));
          id.id_class = cpp_idt::id_classt::SYMBOL;
        }
        const std::string end_id = scope_prefix + "__for_end" + loc_suffix;
        const std::string end_base = "__for_end" + loc_suffix;
        {
          auxiliary_symbolt sym;
          sym.name = end_id;
          sym.base_name = end_base;
          sym.type = end_call.type();
          sym.mode = ID_cpp;
          sym.module = module;
          sym.location = loc;
          sym.is_file_local = true;
          sym.is_thread_local = true;
          sym.is_lvalue = true;
          symbol_table.insert(std::move(sym));
          cpp_idt &id =
            cpp_scopes.put_into_scope(symbol_table.lookup_ref(end_id));
          id.id_class = cpp_idt::id_classt::SYMBOL;
        }

        symbol_exprt begin_sym_expr(begin_id, iter_type);
        symbol_exprt end_sym_expr(end_id, end_call.type());

        // Helper that produces a cpp_namet referring to a given
        // auxiliary symbol's base name.  Pre-typechecked symbol
        // expressions are missing some lvalue/scope annotations
        // that the parser-emitted form has, which causes the
        // operator-overload resolver to silently miss matches.
        // Building a `cpp_namet` and letting `typecheck_expr_main`
        // resolve it through the standard name-lookup path
        // restores the annotations.
        auto sym_use = [&](const irep_idt &sym_id) -> exprt
        {
          cpp_namet n{symbol_table.lookup_ref(sym_id).base_name, loc};
          return static_cast<const exprt &>(static_cast<const irept &>(n));
        };

        codet begin_init(ID_assign);
        begin_init.copy_to_operands(begin_sym_expr);
        begin_init.copy_to_operands(begin_call);
        begin_init.add_source_location() = loc;

        codet end_init(ID_assign);
        end_init.copy_to_operands(end_sym_expr);
        end_init.copy_to_operands(end_call);
        end_init.add_source_location() = loc;

        // Loop body: var = *__begin; body;
        // Resolve the user-side declaration the same way the
        // array path does: extract its base name and type
        // (deducing `auto` from `*__begin`).
        cpp_declarationt &cpp_decl = static_cast<cpp_declarationt &>(decl_op);

        // N5008 [stmt.iter.general]/1: the for-range-declaration may be a
        // STRUCTURED-BINDING declaration (`for(auto [a, b] : range)`),
        // recorded by the parser as a `bindings` attribute with no
        // declarator.  Lower it by prepending a structured_binding
        // statement over `*__begin` to the loop body ([dcl.struct.
        // bind]); the existing statement handler decomposes it.
        if(!cpp_decl.find(irep_idt("bindings")).get_sub().empty())
        {
          exprt deref_expr(ID_dereference);
          deref_expr.copy_to_operands(sym_use(begin_id));

          codet sb(irep_idt("structured_binding"), {std::move(deref_expr)});
          sb.add(irep_idt("bindings")) = cpp_decl.find(irep_idt("bindings"));
          if(cpp_decl.get_bool(ID_C_reference))
            sb.set(ID_C_reference, true);
          sb.add_source_location() = loc;

          code_blockt body_with_sb;
          body_with_sb.add(std::move(sb));
          body_with_sb.add(std::move(to_code(body)));
          body_with_sb.add_source_location() = loc;

          const bool old_break_is_allowed2 = break_is_allowed;
          const bool old_continue_is_allowed2 = continue_is_allowed;
          break_is_allowed = continue_is_allowed = true;
          typecheck_code(body_with_sb);
          break_is_allowed = old_break_is_allowed2;
          continue_is_allowed = old_continue_is_allowed2;

          exprt cond(ID_notequal);
          cond.copy_to_operands(sym_use(begin_id));
          cond.copy_to_operands(sym_use(end_id));
          typecheck_expr(cond);

          exprt iter(ID_side_effect);
          iter.set(ID_statement, ID_preincrement);
          iter.copy_to_operands(sym_use(begin_id));
          typecheck_expr(iter);

          code_fort for_code(
            code_skipt{},
            std::move(cond),
            std::move(iter),
            std::move(body_with_sb));
          for_code.add_source_location() = loc;

          code_blockt outer;
          outer.append(range_init);
          outer.add(std::move(begin_init));
          outer.add(std::move(end_init));
          outer.add(std::move(for_code));
          outer.add_source_location() = loc;

          code = std::move(outer);
          return;
        }

        PRECONDITION(!cpp_decl.declarators().empty());
        cpp_declaratort &declarator = cpp_decl.declarators().front();
        const irep_idt &var_base_name =
          declarator.name().get_sub().front().get(ID_identifier);

        // Compute *__begin to deduce auto.  Pass the receiver as
        // a cpp_namet referring to the auxiliary symbol; the
        // typechecker's standard cpp_name resolution path produces
        // the same symbol_exprt as the parser would for
        // `*__for_begin`, with all the lvalue/scope annotations
        // intact.  (Constructing a symbol_exprt directly skips
        // some of those annotations, causing operator overload
        // resolution to silently miss matches.)
        exprt deref_expr(ID_dereference);
        deref_expr.copy_to_operands(sym_use(begin_id));
        typecheck_expr(deref_expr);

        // N5008 [stmt.ranged]/1: the loop variable is declared with its
        // FULL declarator (`for (symbolt *p : l)` declares a pointer).
        // Taking only the declaration's type ignored the declarator's
        // pointer/reference layers: `p` got the CLASS type, and `p->x`
        // then resolved as an overloaded operator-> ([over.ref])
        // instead of the built-in pointer access ("symbol 'operator->'
        // is unknown"; the get_module.cpp dog-food shape).
        // The `&' of `const auto &x' is a declarator layer as well:
        // taking the declaration's type alone made every reference loop
        // variable a by-VALUE copy of the element (`for(auto &x : v) x =
        // 7;' left v unchanged; a `const auto &' to a std::list element
        // was a bitwise copy whose self-referential sentinel no longer
        // pointed at itself).  cpp_convert_auto descends through the
        // reference layer and substitutes `auto' by the element type.
        typet var_type = declarator.merge_type(cpp_decl.type());
        if(has_auto(var_type))
          cpp_convert_auto(var_type, deref_expr.type(), get_message_handler());
        typecheck_type(var_type);

        const std::string var_id = scope_prefix + id2string(var_base_name);
        {
          auxiliary_symbolt sym;
          sym.name = var_id;
          sym.base_name = var_base_name;
          sym.type = var_type;
          sym.mode = ID_cpp;
          sym.module = module;
          sym.location = loc;
          sym.is_file_local = true;
          sym.is_thread_local = true;
          sym.is_lvalue = true;
          symbol_table.insert(std::move(sym));

          cpp_idt &scope_id =
            cpp_scopes.put_into_scope(symbol_table.lookup_ref(var_id));
          scope_id.id_class = cpp_idt::id_classt::SYMBOL;
        }
        symbol_exprt var_expr(var_id, var_type);

        // for-range-declaration = *__begin; -- a reference variable (a
        // pointer in CBMC's model) is bound to the element's address
        codet assign_elem(ID_assign);
        assign_elem.copy_to_operands(var_expr);
        if(is_reference(var_type) || is_rvalue_reference(var_type))
        {
          address_of_exprt elem_addr(deref_expr);
          elem_addr.type() = var_type;
          assign_elem.copy_to_operands(std::move(elem_addr));
        }
        else
          assign_elem.copy_to_operands(deref_expr);
        assign_elem.add_source_location() = loc;

        // Loop condition: __begin != __end (operator!= resolution)
        exprt cond(ID_notequal);
        cond.copy_to_operands(sym_use(begin_id));
        cond.copy_to_operands(sym_use(end_id));
        typecheck_expr(cond);

        // Loop iter: ++__begin (operator++ resolution)
        exprt iter(ID_side_effect);
        iter.set(ID_statement, ID_preincrement);
        iter.copy_to_operands(sym_use(begin_id));
        typecheck_expr(iter);

        // Type-check the body
        // Per N5008 [stmt.ranged]: range-based for is a loop, so
        // `break` and `continue` are permitted inside its body.
        // Save and set the flags before recursing into the body so
        // the inner `typecheck_continue` / `typecheck_break` accept
        // the statements; restore on the way out.
        const bool old_break_is_allowed = break_is_allowed;
        const bool old_continue_is_allowed = continue_is_allowed;
        break_is_allowed = continue_is_allowed = true;
        typecheck_code(body);
        break_is_allowed = old_break_is_allowed;
        continue_is_allowed = old_continue_is_allowed;

        code_blockt loop_body;
        loop_body.add(std::move(assign_elem));
        loop_body.add(std::move(body));
        loop_body.add_source_location() = loc;

        code_fort for_code(
          code_skipt{}, std::move(cond), std::move(iter), std::move(loop_body));
        for_code.add_source_location() = loc;

        code_blockt outer;
        outer.append(range_init);
        outer.add(std::move(begin_init));
        outer.add(std::move(end_init));
        outer.add(std::move(for_code));
        outer.add_source_location() = loc;

        code = std::move(outer);
        return;
      }

      error().source_location = loc;
      error() << "range-based for requires an array type" << eom;
      throw 0;
    }

    const exprt array_size =
      typecast_exprt(to_array_type(range_type).size(), size_type());
    const typet &elem_type = to_array_type(range_type).element_type();

    // Extract variable name from the declaration
    cpp_declarationt &cpp_decl = static_cast<cpp_declarationt &>(decl_op);
    PRECONDITION(!cpp_decl.declarators().empty());
    cpp_declaratort &declarator = cpp_decl.declarators().front();
    const irep_idt &var_base_name =
      declarator.name().get_sub().front().get(ID_identifier);

    // Resolve auto type — handle bare `auto`, `const auto&`,
    // `auto*`, `auto&`, etc. by substituting the array element
    // type into any `auto` token within the declared type.
    // N5008 [stmt.ranged]/1: merge the full declarator, as in the
    // class-range branch above (`const symbolt *p` is a pointer, `auto
    // &x' a reference -- see there).
    typet var_type = declarator.merge_type(cpp_decl.type());
    if(has_auto(var_type))
      cpp_convert_auto(var_type, elem_type, get_message_handler());
    typecheck_type(var_type);

    // Create the loop variable via a normal declaration
    const std::string scope_prefix =
      id2string(cpp_scopes.current_scope().prefix);

    // Index variable: __CPROVER_size_t __range_i
    const std::string idx_id = scope_prefix + "__range_i";
    {
      auxiliary_symbolt sym;
      sym.name = idx_id;
      sym.base_name = "__range_i";
      sym.type = size_type();
      sym.mode = ID_cpp;
      sym.module = module;
      sym.location = loc;
      sym.is_file_local = true;
      sym.is_thread_local = true;
      sym.is_lvalue = true;
      symbol_table.insert(std::move(sym));
    }
    symbol_exprt idx_expr(idx_id, size_type());

    // Loop variable
    const std::string var_id = scope_prefix + id2string(var_base_name);
    {
      auxiliary_symbolt sym;
      sym.name = var_id;
      sym.base_name = var_base_name;
      sym.type = var_type;
      sym.mode = ID_cpp;
      sym.module = module;
      sym.location = loc;
      sym.is_file_local = true;
      sym.is_thread_local = true;
      sym.is_lvalue = true;
      symbol_table.insert(std::move(sym));

      cpp_idt &scope_id =
        cpp_scopes.put_into_scope(symbol_table.lookup_ref(var_id));
      scope_id.id_class = cpp_idt::id_classt::SYMBOL;
    }
    symbol_exprt var_expr(var_id, var_type);

    // init: __range_i = 0
    codet init_code(ID_assign);
    init_code.copy_to_operands(idx_expr);
    init_code.copy_to_operands(from_integer(0, size_type()));
    init_code.add_source_location() = loc;

    // cond: __range_i < N
    binary_relation_exprt cond(idx_expr, ID_lt, array_size);
    cond.add_source_location() = loc;

    // iter: ++__range_i
    side_effect_exprt iter(ID_preincrement, size_type(), loc);
    iter.copy_to_operands(idx_expr);

    // var = range[__range_i]  (a reference variable: var = &range[i])
    index_exprt elem(range_op, idx_expr);
    codet assign_elem(ID_assign);
    assign_elem.copy_to_operands(var_expr);
    if(is_reference(var_type) || is_rvalue_reference(var_type))
    {
      address_of_exprt elem_addr(elem);
      elem_addr.type() = var_type;
      assign_elem.copy_to_operands(std::move(elem_addr));
    }
    else
      assign_elem.copy_to_operands(elem);
    assign_elem.add_source_location() = loc;

    // Type-check the body
    // Per N5008 [stmt.ranged]: range-based for is a loop, so
    // `break` and `continue` are permitted inside its body.
    {
      const bool old_break_is_allowed = break_is_allowed;
      const bool old_continue_is_allowed = continue_is_allowed;
      break_is_allowed = continue_is_allowed = true;
      typecheck_code(body);
      break_is_allowed = old_break_is_allowed;
      continue_is_allowed = old_continue_is_allowed;
    }

    // Build: { var = range[__i]; body; }
    code_blockt loop_body;
    loop_body.add(std::move(assign_elem));
    loop_body.add(std::move(body));
    loop_body.add_source_location() = loc;

    code_fort for_code(
      std::move(init_code),
      std::move(cond),
      std::move(iter),
      std::move(loop_body));
    for_code.add_source_location() = loc;

    if(arr_init.has_value())
    {
      code_blockt block;
      block.add(std::move(*arr_init));
      block.add(std::move(for_code));
      block.add_source_location() = loc;
      code = std::move(block);
    }
    else
    {
      code = std::move(for_code);
    }
  }
  else if(statement == "structured_binding")
  {
    // C++17 structured bindings: auto [a, b] = expr;
    // Lower to assignments from struct members.
    code.type() = empty_typet();
    source_locationt loc = code.source_location();

    PRECONDITION(code.operands().size() == 1);
    exprt init = code.op0();
    typecheck_expr(init);

    const irept &bindings = code.find(irep_idt("bindings"));
    const auto &binding_list = bindings.get_sub();

    // N5008 [dcl.struct.bind]/1: the declaration introduces a hidden variable
    // `e' per structured-binding declaration; each one gets its own symbol
    // (a second declaration in the same scope must not reuse -- with a
    // different type -- the first one's).
    const std::string sb_scope_prefix =
      id2string(cpp_scopes.current_scope().prefix);
    std::string sb_hidden_id = sb_scope_prefix + "__sb";
    for(std::size_t n = 1; symbol_table.has_symbol(sb_hidden_id); ++n)
      sb_hidden_id = sb_scope_prefix + "__sb$" + std::to_string(n);

    // N5008 [dcl.struct.bind]/1 with [class.temporary]/6: for `auto &&[a, b]
    // = prvalue' (or `const auto &') the hidden variable is a reference bound
    // to a materialised temporary whose lifetime is EXTENDED to that of the
    // reference; for `auto [a, b] = prvalue' it is an object initialised from
    // the prvalue.  Either way the source must outlive the initialiser's
    // full-expression: the tuple-like lowering below keeps a pointer to the
    // source and calls get<i> on it afterwards, so a prvalue source is
    // materialised here into an object of the enclosing scope (the bindings
    // otherwise read a temporary that had already been destroyed).
    code_blockt sb_prologue;
    sb_prologue.add_source_location() = loc;
    // (A braced aggregate literal `S{7, 8}' is a prvalue in C++ although
    // the shared C machinery marks a compound literal as an lvalue; treat
    // the value-producing expression forms as prvalues regardless.)
    const bool init_is_prvalue =
      !init.get_bool(ID_C_lvalue) || init.id() == ID_struct ||
      init.id() == ID_array || init.id() == ID_side_effect ||
      init.id() == ID_typecast || init.id() == ID_compound_literal;
    if(init_is_prvalue && !is_reference(init.type()))
    {
      const std::string obj_id = sb_hidden_id + "$obj";
      auxiliary_symbolt sym;
      sym.name = obj_id;
      sym.base_name = "__sb$obj";
      sym.type = init.type();
      sym.mode = ID_cpp;
      sym.module = module;
      sym.location = loc;
      sym.is_file_local = true;
      sym.is_thread_local = true;
      sym.is_lvalue = true;
      symbol_table.insert(std::move(sym));
      // like the other hidden symbols of this lowering, `e' is assigned,
      // not declared here: a declaration would scope it to this block
      symbol_exprt obj_expr(obj_id, init.type());
      codet assign(ID_assign);
      assign.copy_to_operands(obj_expr);
      assign.copy_to_operands(init);
      assign.add_source_location() = loc;
      sb_prologue.add(std::move(assign));
      obj_expr.set(ID_C_lvalue, true);
      init = obj_expr;
    }

    structured_binding_object = init;

    // Get the struct type
    typet init_type = init.type();
    if(init_type.id() == ID_struct_tag)
      init_type = follow_tag(to_struct_tag_type(init_type));

    if(init_type.id() != ID_struct && init_type.id() != ID_array)
    {
      error().source_location = loc;
      error() << "structured bindings require a struct/class or array type"
              << eom;
      throw 0;
    }

    if(init_type.id() == ID_array)
    {
      // Array structured binding: auto [a, b, c] = arr;
      const array_typet &arr_type = to_array_type(init_type);
      const typet &elem_type = arr_type.element_type();

      const std::string scope_prefix =
        id2string(cpp_scopes.current_scope().prefix);
      const std::string sb_id = sb_hidden_id;
      {
        auxiliary_symbolt sym;
        sym.name = sb_id;
        sym.base_name = "__sb";
        sym.type = init.type();
        sym.mode = ID_cpp;
        sym.module = module;
        sym.location = loc;
        sym.is_file_local = true;
        sym.is_thread_local = true;
        sym.is_lvalue = true;
        sym.value = init;
        symbol_table.insert(std::move(sym));
      }
      symbol_exprt sb_expr(sb_id, init.type());

      code_blockt block;
      block.add_source_location() = loc;

      codet sb_assign(ID_assign);
      sb_assign.copy_to_operands(sb_expr);
      sb_assign.copy_to_operands(init);
      sb_assign.add_source_location() = loc;
      block.add(std::move(sb_assign));

      for(std::size_t i = 0; i < binding_list.size(); ++i)
      {
        const irep_idt &name = binding_list[i].id();
        const std::string var_id = scope_prefix + id2string(name);
        {
          auxiliary_symbolt sym;
          sym.name = var_id;
          sym.base_name = name;
          sym.type = elem_type;
          sym.mode = ID_cpp;
          sym.module = module;
          sym.location = loc;
          sym.is_file_local = true;
          sym.is_thread_local = true;
          sym.is_lvalue = true;
          symbol_table.insert(std::move(sym));
          const symbolt &inserted = symbol_table.lookup_ref(var_id);
          cpp_idt &id = cpp_scopes.put_into_scope(inserted);
          id.id_class = cpp_idt::id_classt::SYMBOL;
        }
        symbol_exprt var_expr(var_id, elem_type);
        index_exprt member(sb_expr, from_integer(i, c_index_type()), elem_type);
        codet assign(ID_assign);
        assign.copy_to_operands(var_expr);
        assign.copy_to_operands(member);
        assign.add_source_location() = loc;
        block.add(std::move(assign));
      }

      if(!sb_prologue.statements().empty())
      {
        for(auto &st : block.statements())
          sb_prologue.add(std::move(st));
        block = std::move(sb_prologue);
      }
      code.swap(block);
      return;
    }

    // [dcl.struct.bind]/7: if std::tuple_size<E> is a complete type with a
    // member named `value`, the structured binding uses the "tuple-like"
    // protocol: the i-th name is bound to get<i>(e) (found by member lookup or
    // ADL), with type std::tuple_element<i, E>::type.  The data members of E
    // are not used in this case (their order may differ from the get<i> order,
    // e.g. for std::tuple).  Probe for std::tuple_size<E>::value; if present,
    // decompose via get<i>.
    {
      exprt ts_probe{ID_cpp_name};
      {
        auto &sub = ts_probe.get_sub();
        sub.push_back(irept{ID_name});
        sub.back().set(ID_identifier, "std");
        sub.push_back(irept{ID_scope_resolution});
        sub.push_back(irept{ID_name});
        sub.back().set(ID_identifier, "tuple_size");
        irept targs{ID_template_args};
        targs.add(ID_arguments)
          .get_sub()
          .push_back(static_cast<const irept &>(type_exprt{init.type()}));
        sub.push_back(targs);
        sub.push_back(irept{ID_scope_resolution});
        sub.push_back(irept{ID_name});
        sub.back().set(ID_identifier, "value");
      }
      ts_probe.add_source_location() = loc;

      bool has_tuple_size = false;
      mp_integer ts_value = 0;
      {
        const std::size_t saved_errors =
          get_message_handler().get_message_count(messaget::M_ERROR);
        const unsigned saved_verbosity = get_message_handler().get_verbosity();
        get_message_handler().set_verbosity(0);
        try
        {
          cpp_save_scopet save_scope(cpp_scopes);
          exprt probe = ts_probe;
          typecheck_expr(probe);
          make_constant(probe);
          const auto v = numeric_cast<mp_integer>(probe);
          if(v.has_value())
          {
            has_tuple_size = true;
            ts_value = *v;
          }
        }
        catch(...)
        {
          get_message_handler().set_message_count(
            messaget::M_ERROR, saved_errors);
        }
        get_message_handler().set_verbosity(saved_verbosity);
      }

      // Eligibility probe: the get-protocol is only usable if get<0>(e) itself
      // resolves.  Some library types have a tuple_size specialization yet
      // their get<i> cannot be evaluated here (e.g. std::tuple's heavily
      // constrained accessors); for those, fall back to the data-member
      // decomposition below rather than silently dropping the bindings.
      if(has_tuple_size && ts_value > 0)
      {
        const std::size_t saved_errors =
          get_message_handler().get_message_count(messaget::M_ERROR);
        const unsigned saved_verbosity = get_message_handler().get_verbosity();
        get_message_handler().set_verbosity(0);
        try
        {
          cpp_save_scopet save_scope(cpp_scopes);
          exprt get_name{ID_cpp_name};
          {
            auto &sub = get_name.get_sub();
            sub.push_back(irept{ID_name});
            sub.back().set(ID_identifier, "get");
            irept targs{ID_template_args};
            targs.add(ID_arguments)
              .get_sub()
              .push_back(from_integer(0, size_type()));
            sub.push_back(targs);
            get_name.add_source_location() = loc;
          }
          exprt probe_arg = init;
          side_effect_expr_function_callt probe_call{
            get_name, {probe_arg}, uninitialized_typet{}, loc};
          typecheck_expr(probe_call);
          if(
            probe_call.type().is_nil() || probe_call.type().id() == ID_empty ||
            probe_call.type().id().empty())
            has_tuple_size = false;
        }
        catch(...)
        {
          has_tuple_size = false;
          get_message_handler().set_message_count(
            messaget::M_ERROR, saved_errors);
        }
        get_message_handler().set_verbosity(saved_verbosity);
      }

      if(has_tuple_size)
      {
        if(ts_value != binding_list.size())
        {
          error().source_location = loc;
          error() << "structured binding count (" << binding_list.size()
                  << ") does not match std::tuple_size (" << ts_value << ")"
                  << eom;
          throw 0;
        }

        const std::string scope_prefix =
          id2string(cpp_scopes.current_scope().prefix);

        // __sb is a reference (pointer) to the source object -- the original
        // lvalue or the materialised temporary (`__sb$obj', see above).  We
        // deliberately do not copy the whole object for an `auto` (by-value)
        // binding of an lvalue: copying it would invoke its copy constructor,
        // which for some library types (e.g. std::tuple, whose constructors
        // are heavily constrained) cannot be evaluated here.
        const std::string sb_id = sb_hidden_id;
        typet sb_type = pointer_type(init.type());
        sb_type.set(ID_C_reference, true);
        {
          auxiliary_symbolt sym;
          sym.name = sb_id;
          sym.base_name = "__sb";
          sym.type = sb_type;
          sym.mode = ID_cpp;
          sym.module = module;
          sym.location = loc;
          sym.is_file_local = true;
          sym.is_thread_local = true;
          sym.is_lvalue = true;
          symbol_table.insert(std::move(sym));
        }

        code_blockt block;
        block.add_source_location() = loc;

        symbol_exprt sb_expr{sb_id, sb_type};
        {
          codet sb_assign{ID_assign};
          sb_assign.copy_to_operands(sb_expr);
          sb_assign.copy_to_operands(address_of_exprt{init});
          sb_assign.add_source_location() = loc;
          block.add(std::move(sb_assign));
        }

        // get<i> is applied to *__sb (the source object).
        exprt get_arg = dereference_exprt{sb_expr, init.type()};

        for(std::size_t i = 0; i < binding_list.size(); ++i)
        {
          const irep_idt &name = binding_list[i].id();

          // Build get<i>(<object>) -- unqualified, so ADL finds the namespace
          // get (member lookup is not modelled separately here).
          exprt get_name{ID_cpp_name};
          {
            auto &sub = get_name.get_sub();
            sub.push_back(irept{ID_name});
            sub.back().set(ID_identifier, "get");
            irept targs{ID_template_args};
            targs.add(ID_arguments)
              .get_sub()
              .push_back(from_integer(i, size_type()));
            sub.push_back(targs);
            get_name.add_source_location() = loc;
          }
          side_effect_expr_function_callt get_call{
            get_name, {get_arg}, uninitialized_typet{}, loc};
          typecheck_expr(get_call);

          // The binding refers to the result of get<i>; a reference for an
          // auto& binding, a copy for an auto binding.
          // N5008 [dcl.struct.bind]/7: each binding is a REFERENCE (Ti& or
          // Ti&&) initialised with get<i>(e) -- writing through `r' in
          // `auto &&[r, s] = std::pair<int &, int>(z, 1); r = 10;' writes z.
          // A get<i> returning a reference arrives here as an lvalue
          // dereference of its result; bind by address.  A get<i>
          // returning a prvalue would bind Ti&& to a temporary whose
          // lifetime is extended to the binding's: keep it as a copy.
          typet binding_type = get_call.type();
          exprt binding_init = get_call;
          if(is_reference(binding_type))
          {
            // (not the current representation of reference returns, kept
            // for robustness)
          }
          else if(get_call.get_bool(ID_C_lvalue))
          {
            binding_type = pointer_type(binding_type);
            binding_type.set(ID_C_reference, true);
            binding_init = address_of_exprt{get_call};
          }

          const std::string var_id = scope_prefix + id2string(name);
          {
            auxiliary_symbolt sym;
            sym.name = var_id;
            sym.base_name = name;
            sym.type = binding_type;
            sym.mode = ID_cpp;
            sym.module = module;
            sym.location = loc;
            sym.is_file_local = true;
            sym.is_thread_local = true;
            sym.is_lvalue = true;
            symbol_table.insert(std::move(sym));
            cpp_idt &scope_id =
              cpp_scopes.put_into_scope(symbol_table.lookup_ref(var_id));
            scope_id.id_class = cpp_idt::id_classt::SYMBOL;
          }

          symbol_exprt var_expr{var_id, binding_type};
          codet assign{ID_assign};
          assign.copy_to_operands(var_expr);
          assign.copy_to_operands(binding_init);
          assign.add_source_location() = loc;
          block.add(std::move(assign));
        }

        if(!sb_prologue.statements().empty())
        {
          for(auto &st : block.statements())
            sb_prologue.add(std::move(st));
          block = std::move(sb_prologue);
        }
        code.swap(block);
        return;
      }
    }

    const struct_typet &struct_type = to_struct_type(init_type);
    const auto &components = struct_type.components();

    // Collect non-static data members
    std::vector<const struct_typet::componentt *> data_members;
    for(const auto &comp : components)
    {
      if(
        !comp.get_bool(ID_is_static) && !comp.get_bool(ID_is_type) &&
        !comp.get_bool(ID_C_is_padding) && comp.type().id() != ID_code)
        data_members.push_back(&comp);
    }

    if(binding_list.size() != data_members.size())
    {
      error().source_location = loc;
      error() << "structured binding count (" << binding_list.size()
              << ") does not match member count (" << data_members.size() << ")"
              << eom;
      throw 0;
    }

    const std::string scope_prefix =
      id2string(cpp_scopes.current_scope().prefix);

    const bool is_ref = code.get_bool(ID_C_reference);

    // Hidden variable for the source object
    const std::string sb_id = sb_hidden_id;
    {
      auxiliary_symbolt sym;
      sym.name = sb_id;
      sym.base_name = "__sb";
      if(is_ref)
      {
        // For auto& bindings, __sb is a reference to the source
        typet ref_type = pointer_type(init.type());
        ref_type.set(ID_C_reference, true);
        sym.type = ref_type;
      }
      else
      {
        sym.type = init.type();
      }
      sym.mode = ID_cpp;
      sym.module = module;
      sym.location = loc;
      sym.is_file_local = true;
      sym.is_thread_local = true;
      sym.is_lvalue = true;
      sym.value = init;
      symbol_table.insert(std::move(sym));
    }

    code_blockt block;
    block.add_source_location() = loc;

    if(is_ref)
    {
      // For auto& [a,b] = obj; make bindings be references to obj's members
      symbol_exprt sb_expr(sb_id, pointer_type(init.type()));
      sb_expr.type().set(ID_C_reference, true);

      codet sb_assign(ID_assign);
      sb_assign.copy_to_operands(sb_expr);
      sb_assign.copy_to_operands(address_of_exprt(init));
      sb_assign.add_source_location() = loc;
      block.add(std::move(sb_assign));

      dereference_exprt deref_sb(sb_expr, init.type());

      for(std::size_t i = 0; i < binding_list.size(); ++i)
      {
        const irep_idt &name = binding_list[i].id();
        const auto &comp = *data_members[i];

        typet ref_type = pointer_type(comp.type());
        ref_type.set(ID_C_reference, true);

        const std::string var_id = scope_prefix + id2string(name);
        {
          auxiliary_symbolt sym;
          sym.name = var_id;
          sym.base_name = name;
          sym.type = ref_type;
          sym.mode = ID_cpp;
          sym.module = module;
          sym.location = loc;
          sym.is_file_local = true;
          sym.is_thread_local = true;
          sym.is_lvalue = true;
          symbol_table.insert(std::move(sym));

          cpp_idt &scope_id =
            cpp_scopes.put_into_scope(symbol_table.lookup_ref(var_id));
          scope_id.id_class = cpp_idt::id_classt::SYMBOL;
        }

        symbol_exprt var_expr(var_id, ref_type);
        member_exprt member(deref_sb, comp.get_name(), comp.type());
        codet assign(ID_assign);
        assign.copy_to_operands(var_expr);
        assign.copy_to_operands(address_of_exprt(member));
        assign.add_source_location() = loc;
        block.add(std::move(assign));
      }

      if(!sb_prologue.statements().empty())
      {
        for(auto &st : block.statements())
          sb_prologue.add(std::move(st));
        block = std::move(sb_prologue);
      }
      code = std::move(block);
      return;
    }

    symbol_exprt sb_expr(sb_id, init.type());

    // Assign __sb = init
    codet sb_assign(ID_assign);
    sb_assign.copy_to_operands(sb_expr);
    sb_assign.copy_to_operands(init);
    sb_assign.add_source_location() = loc;
    block.add(std::move(sb_assign));

    // Create binding variables as copies of members
    for(std::size_t i = 0; i < binding_list.size(); ++i)
    {
      const irep_idt &name = binding_list[i].id();
      const auto &comp = *data_members[i];

      const std::string var_id = scope_prefix + id2string(name);
      {
        auxiliary_symbolt sym;
        sym.name = var_id;
        sym.base_name = name;
        sym.type = comp.type();
        sym.mode = ID_cpp;
        sym.module = module;
        sym.location = loc;
        sym.is_file_local = true;
        sym.is_thread_local = true;
        sym.is_lvalue = true;
        member_exprt member(sb_expr, comp.get_name(), comp.type());
        sym.value = member;
        symbol_table.insert(std::move(sym));

        cpp_idt &scope_id =
          cpp_scopes.put_into_scope(symbol_table.lookup_ref(var_id));
        scope_id.id_class = cpp_idt::id_classt::SYMBOL;
      }

      symbol_exprt var_expr(var_id, comp.type());
      member_exprt member(sb_expr, comp.get_name(), comp.type());
      codet assign(ID_assign);
      assign.copy_to_operands(var_expr);
      assign.copy_to_operands(member);
      assign.add_source_location() = loc;
      block.add(std::move(assign));
    }

    if(!sb_prologue.statements().empty())
    {
      for(auto &st : block.statements())
        sb_prologue.add(std::move(st));
      block = std::move(sb_prologue);
    }
    code = std::move(block);
  }
  else
    c_typecheck_baset::typecheck_code(code);
}

/// Tag every bare `throw;` (a throw side-effect with no operand -- a rethrow)
/// reachable in \p e, but not already tagged, with \p handler_id.  Used to
/// record, for a rethrow lexically inside a handler, which handler's exception
/// it re-propagates (N5008 [expr.throw]/3).  Because inner handlers are
/// type-checked before their enclosing handler, a rethrow that already carries
/// a tag belongs to an inner handler and is left untouched, so each rethrow is
/// attributed to its innermost enclosing handler.
static void tag_rethrow_handler(exprt &e, const irep_idt &handler_id)
{
  if(
    e.id() == ID_side_effect && e.get(ID_statement) == ID_throw &&
    e.operands().empty() && e.get("#rethrow_handler").empty())
  {
    e.set("#rethrow_handler", handler_id);
  }

  for(auto &op : e.operands())
    tag_rethrow_handler(op, handler_id);
}

void cpp_typecheckt::typecheck_try_catch(codet &code)
{
  bool first = true;

  for(auto &op : code.operands())
  {
    if(first)
    {
      // this is the 'try'
      next_block_scope_is_try = to_code(op).get_statement() == ID_block;
      typecheck_code(to_code(op));
      next_block_scope_is_try = false;
      first = false;
    }
    else
    {
      // This is (one of) the catch clauses.
      code_blockt &catch_block = to_code_block(to_code(op));

      // look at the catch operand
      auto &statements = catch_block.statements();
      PRECONDITION(!statements.empty());

      if(statements.front().get_statement() == ID_ellipsis)
      {
        statements.erase(statements.begin());
        op.set("#cpp_handler", ID_ellipsis);

        // do body
        typecheck_code(catch_block);
      }
      else
      {
        {
          codet &decl_stmt = to_code(statements.front());
          if(
            decl_stmt.get_statement() != ID_decl ||
            decl_stmt.operands().size() != 1 ||
            decl_stmt.op0().id() != ID_cpp_declaration)
          {
            error().source_location = catch_block.source_location();
            error() << "expected type name in catch clause" << eom;
            throw 0;
          }
          cpp_declarationt &cpp_declaration =
            to_cpp_declaration(decl_stmt.op0());

          if(cpp_declaration.declarators().size() != 1)
          {
            error().source_location = catch_block.source_location();
            error() << "expected single declarator in catch clause" << eom;
            throw 0;
          }
          cpp_declaratort &declarator = cpp_declaration.declarators().front();

          // N5008 [except.handle]/15: a parameter of reference type binds
          // to the exception object (remove_cpp_exceptions, prepare_handler);
          // it stays a reference

          // The catch variable's value is supplied by the exception object at
          // runtime ([except.handle]); the front-end only needs to declare it.
          // Mark a placeholder initializer that convert_initializer turns into
          // a nondet initialization, so the type-checker does not synthesise a
          // spurious construction.  An `int` 0 placeholder (the previous
          // behaviour) made a class-typed catch variable try to construct its
          // class from an int -- which failed ("found no match for symbol 'X'",
          // argument `signed int`) for every class without a matching int
          // constructor, including move-only classes whose copy constructor is
          // deleted.
          if(declarator.value().is_nil())
          {
            exprt placeholder = from_integer(0, signed_int_type());
            already_typechecked_exprt::make_already_typechecked(placeholder);
            placeholder.set("#exception_catch_init", true);
            declarator.value() = std::move(placeholder);
          }
        }

        // typecheck the body
        typecheck_code(catch_block);

        // the declaration is now in a decl_block
        CHECK_RETURN(!catch_block.statements().empty());
        CHECK_RETURN(
          catch_block.statements().front().get_statement() == ID_decl_block);

        // get the declaration
        const code_frontend_declt &code_decl = to_code_frontend_decl(
          to_code(catch_block.statements().front().op0()));

        // get the type
        const typet &type = code_decl.symbol().type();

        // annotate exception ID
        op.set(ID_exception_id, cpp_exception_id(type, *this));

        // record, for any bare `throw;` lexically inside this handler, that it
        // re-propagates the exception this handler is handling ([expr.throw]/3,
        // [except.handle]/10 /8).  Keyed by the catch variable's identifier,
        // which is also how remove_cpp_exceptions identifies the handler.
        tag_rethrow_handler(catch_block, code_decl.symbol().get_identifier());
        // the end of the handler destroys the exception object unless it is
        // rethrown ([except.throw]/4; goto conversion, remove_cpp_exceptions)
        op.set("#cpp_handler", code_decl.symbol().get_identifier());
      }
    }
  }
}

void cpp_typecheckt::typecheck_ifthenelse(code_ifthenelset &code)
{
  // In addition to the C syntax, C++ also allows a declaration
  // as condition. E.g.,
  // if(void *p=...) ...

  if(code.cond().id() == ID_code)
  {
    // C++ [stmt.pre]/4-6, [basic.scope.block]/1, [stmt.if]: the condition may
    // be a declaration.  The value of such a condition is the value of the
    // declared variable contextually converted to bool, and the declaration is
    // in scope throughout both substatements.  Rewrite
    //   if(T v = init) S1 [else S2]
    // into the equivalent
    //   { T v = init; if(v) S1 [else S2] }
    // mirroring the existing handling of declaration conditions in
    // typecheck_while / typecheck_switch.  (Previously only the declaration was
    // type-checked and the condition was left as the declaration code, so the
    // branch was never taken -- e.g. libstdc++'s `if (size_type __n = _M_finish
    // - __pos)` in vector::_M_erase_at_end, used by
    // clear()/resize()/erase(first, last), silently behaved as a no-op.)  N5008
    // [basic.scope.block]/1: the name introduced by a condition declaration is
    // in scope from its point of declaration until the END OF THE
    // SUBSTATEMENTS; it must NOT be visible in the rest of the enclosing block
    // (redeclaring the same name after the if-statement is well-formed --
    // libstdc++'s _Hashtable::_M_insert_unique declares `__node_ptr __node` in
    // an if-condition and `_Scoped_node __node` after it).  Type-check the
    // declaration inside a fresh block scope so the name does not leak into the
    // enclosing scope.
    cpp_save_scopet saved_scope(cpp_scopes);
    cpp_scopes.new_block_scope();

    codet decl = to_code(code.cond());
    typecheck_code(decl);

    // The typechecked declaration may be wrapped in a decl_block.
    codet actual_decl = decl;
    if(actual_decl.get_statement() == ID_decl_block)
    {
      // for an object of class type the block also holds the constructor
      // call (`if(auto r = get())' with an optional<S> r): take the
      // declaration itself
      bool found = false;
      for(const auto &op : actual_decl.operands())
      {
        if(to_code(op).get_statement() == ID_decl)
        {
          actual_decl = to_code(op);
          found = true;
          break;
        }
      }
      DATA_INVARIANT(found, "condition declaration declares an object");
    }

    // Use the declared variable as the condition; typecheck_ifthenelse
    // below converts it to bool ([stmt.pre]/6, [conv.bool]).
    // Converting here as well made the C typechecker re-visit an already
    // converted node, which for a floating-point object is an
    // `ieee_float_notequal' it does not accept ("unexpected expression";
    // libstdc++'s `if (_Tp __a = ...)' in the three-argument std::hypot).
    const auto &decl_symbol = to_code_frontend_decl(actual_decl).symbol();
    code.cond() = decl_symbol;

    // Type-check the condition and both branches as usual (still inside
    // the condition's scope, [basic.scope.block]/1: the name is visible in both
    // substatements).
    c_typecheck_baset::typecheck_ifthenelse(code);

    // Wrap so the declaration executes before, and is in scope of, the
    // if-statement.
    code_ifthenelset if_stmt = code;
    code_blockt new_block;
    new_block.add(std::move(decl));
    new_block.add(std::move(if_stmt));
    new_block.add_source_location() = code.source_location();
    static_cast<codet &>(code).swap(new_block);
  }
  else if(code.get_bool(ID_constexpr))
  {
    // C++17 if constexpr: evaluate condition at compile time and
    // discard the branch not taken so that ill-formed code in the
    // discarded branch does not cause errors.
    {
      // The condition of a constexpr if is manifestly constant-evaluated
      // ([expr.const], [stmt.if]/2), so __builtin_is_constant_evaluated() is
      // true within it ([meta.const.eval]/1).
      constant_expression_contextt constant_expression_guard{*this};
      typecheck_expr(code.cond());
    }
    implicit_typecast_bool(code.cond());
    simplify(code.cond(), *this);

    // N5008 [stmt.if]/2: the condition is a contextually converted constant
    // expression of type bool; [expr.const]/10.9.2: an lvalue-to-rvalue
    // conversion of an object usable in constant expressions -- an element
    // of a constexpr local array (`constexpr _CCC __cat =
    // __compute_comp_type(__type_kinds)' with `constexpr _CCC
    // __type_kinds[] = {...}', libc++'s __get_comp_type) -- is a constant.
    // A constexpr variable's reference is replaced by its initializer, but
    // an array stays a symbol (it must remain an lvalue, see
    // cpp_typecheck_resolvet::convert_identifier), so `__type_kinds[0]' did
    // not fold and both branches were kept, failing return type deduction
    // ("inconsistent deduction for the return type").  Fold through the
    // const objects' initializers as static_assert does.
    if(!code.cond().is_constant())
    {
      exprt folded = code.cond();
      propagate_constants(folded, symbol_table);
      simplify(folded, *this);
      if(folded.is_constant())
        code.cond() = folded;
    }

    if(code.cond().is_true())
    {
      typecheck_code(code.then_case());
      if(code.has_else_case())
        code.else_case() = code_skipt();
    }
    else if(code.cond().is_false())
    {
      code.then_case() = code_skipt();
      if(code.has_else_case())
        typecheck_code(code.else_case());
    }
    else
    {
      // Condition not constant — try both branches but suppress
      // errors.  In well-formed C++, if-constexpr conditions must
      // be constant, but CBMC may fail to evaluate complex type
      // trait expressions.  Suppressing errors prevents ill-formed
      // [stmt.if]/2: for `if constexpr (c) T; else F;`, the
      // discarded substatement is not instantiated.  CBMC's
      // typecheck_ifthenelse still elaborates both branches and
      // may fail on the discarded one; treat the enclosing
      // `if constexpr` as a SFINAE-like context so a failure in
      // the discarded branch is silently swallowed.  Matches the
      // standard's "discarded statement" semantics.
      try
      {
        sfinae_contextt sfinae_guard{*this};
        c_typecheck_baset::typecheck_ifthenelse(code);
      }
      catch(int)
      {
        // Replacing both branches with skip, as was done here, dropped the
        // statement of the branch that the program takes.
        error().source_location = code.cond().source_location();
        error() << "C++ front-end could not evaluate the condition of "
                << "'if constexpr' to a constant, and a branch does not "
                << "type-check" << eom;
        throw 0;
      }
    }
  }
  else
    c_typecheck_baset::typecheck_ifthenelse(code);
}

void cpp_typecheckt::lower_declaration_condition(code_whilet &code)
{
  PRECONDITION(code.cond().id() == ID_code);

  codet decl = to_code(code.cond());
  typecheck_code(decl);

  // The typechecked declaration may be wrapped in a decl_block.
  codet actual_decl = decl;
  if(actual_decl.get_statement() == ID_decl_block)
  {
    // for an object of class type the block also holds the constructor
    // call (`if(auto r = get())' with an optional<S> r): take the
    // declaration itself
    bool found = false;
    for(const auto &op : actual_decl.operands())
    {
      if(to_code(op).get_statement() == ID_decl)
      {
        actual_decl = to_code(op);
        found = true;
        break;
      }
    }
    DATA_INVARIANT(found, "condition declaration declares an object");
  }

  // Extract the declared variable from the declaration
  const auto &decl_symbol = to_code_frontend_decl(actual_decl).symbol();

  // Build: if(!var) break;  -- the `!' is type-checked with the new body
  // and converts its operand to bool itself ([expr.unary.op]/9), so the
  // variable is left unconverted here (see typecheck_ifthenelse).
  code_breakt break_stmt;
  break_stmt.add_source_location() = code.source_location();
  exprt negated{ID_not, typet{}};
  negated.add_to_operands(exprt{decl_symbol});
  negated.add_source_location() = code.source_location();
  code_ifthenelset if_break(std::move(negated), std::move(break_stmt));

  // Build the new body: { decl; if(!var) break; old_body; }
  code_blockt new_body({std::move(decl), std::move(if_break), code.body()});
  new_body.add_source_location() = code.source_location();

  code.cond() = true_exprt();
  code.body() = std::move(new_body);
}

void cpp_typecheckt::typecheck_while(code_whilet &code)
{
  // In addition to the C syntax, C++ also allows a declaration
  // as condition. E.g.,
  // while(void *p=...) ...

  if(code.cond().id() == ID_code)
  {
    // Rewrite into: while(true) { decl; if(!var) break; body; }
    // N5008 [basic.scope.block]/1: scope the condition's name to the statement
    // (see typecheck_ifthenelse).
    cpp_save_scopet saved_scope(cpp_scopes);
    cpp_scopes.new_block_scope();

    lower_declaration_condition(code);

    // Delegate to C typecheck_while for body typechecking and flags
    c_typecheck_baset::typecheck_while(code);
  }
  else
    c_typecheck_baset::typecheck_while(code);
}

/// Whether \p expr has a `continue' statement that is not nested in an
/// iteration statement of \p expr ([stmt.cont]/1).
static bool has_loop_continue(const exprt &expr)
{
  if(expr.id() == ID_code)
  {
    const irep_idt &statement = to_code(expr).get_statement();
    if(statement == ID_continue)
      return true;
    if(statement == ID_while || statement == ID_dowhile || statement == ID_for)
      return false;
  }

  for(const auto &op : expr.operands())
  {
    if(has_loop_continue(op))
      return true;
  }

  return false;
}

/// Replace each `continue' statement in the type-checked \p expr that is not
/// nested in an iteration statement of \p expr by `goto label'.
static void replace_loop_continue(exprt &expr, const irep_idt &label)
{
  if(expr.id() == ID_code && to_code(expr).get_statement() == ID_continue)
  {
    code_gotot goto_label{label};
    goto_label.add_source_location() = expr.source_location();
    expr = std::move(goto_label);
    return;
  }

  // only visit (and so unshare) the operands that have such a statement
  for(auto &op : expr.operands())
  {
    if(has_loop_continue(op))
      replace_loop_continue(op, label);
  }
}

/// N5008 [stmt.for]/1: `for(init; T x = e; inc) S' is equivalent to
/// `{ init while(T x = e) { S inc; } }', except that init is in the scope of
/// the condition, and a `continue' in S runs inc before the condition is
/// evaluated again.  By [stmt.while]/2 the variable is created and destroyed
/// in each iteration, and it is alive while inc runs ([basic.scope.block]/1:
/// inc may name it).  goto conversion's for loop runs inc after the body's
/// scope, so lower the statement to
///   { init; while(true) { T x = e; if(!x) break; S' L: ; inc; } }
/// where S' is S with each `continue' of this loop replaced by `goto L'.
void cpp_typecheckt::typecheck_for(codet &code)
{
  if(code.operands().size() != 4 || code.op1().id() != ID_code)
  {
    c_typecheck_baset::typecheck_for(code);
    return;
  }

  code_fort &for_code = to_code_for(code);
  const source_locationt location = for_code.source_location();

  // one scope for the init-statement and the condition
  cpp_save_scopet saved_scope(cpp_scopes);
  cpp_scopes.new_block_scope();

  code_blockt result;
  result.add_source_location() = location;
  result.set(
    ID_C_end_location,
    for_code.body().get_statement() == ID_block
      ? to_code_block(for_code.body()).end_location()
      : for_code.body().source_location());

  if(for_code.init().is_not_nil())
  {
    codet init = to_code(for_code.init());
    typecheck_code(init);
    result.add(std::move(init));
  }

  code_whilet loop{for_code.cond(), for_code.body()};
  loop.add_source_location() = location;
  // loop contracts
  for(const irep_idt &spec :
      {ID_C_spec_loop_invariant,
       ID_C_spec_decreases,
       ID_C_spec_assigns,
       ID_C_spec_frees})
  {
    if(for_code.find(spec).is_not_nil())
      loop.add(spec) = for_code.find(spec);
  }

  lower_declaration_condition(loop);
  c_typecheck_baset::typecheck_while(loop);

  // the type-checked body is { decl; if(!x) break; S }
  code_blockt &body = to_code_block(loop.body());
  if(has_loop_continue(body))
  {
    const irep_idt label = CPROVER_PREFIX "for_continue_" +
                           std::to_string(++for_continue_label_count);
    replace_loop_continue(body, label);
    code_labelt continue_target{label, code_skipt{}};
    continue_target.add_source_location() = location;
    body.add(std::move(continue_target));
  }

  if(for_code.iter().is_not_nil())
  {
    exprt iter = for_code.iter();
    typecheck_expr(iter);
    code_expressiont iteration{std::move(iter)};
    iteration.add_source_location() = iteration.expression().source_location();
    body.add(std::move(iteration));
  }

  result.add(std::move(loop));
  code.swap(result);
}

/// N5008 [stmt.switch]/2: a case label is a converted constant expression
/// ([expr.const]); type-check it in a constant-expression context, so that a
/// call of a constexpr or consteval function in it is evaluated -- GCC 16's
/// __should_escape_ascii switches over `case _Esc::_S_tab()[0]:`.
void cpp_typecheckt::typecheck_switch_case(code_switch_caset &code)
{
  if(code.operands().size() != 2 || code.is_default() || !case_is_allowed)
  {
    c_typecheck_baset::typecheck_switch_case(code); // diagnostics, default
    return;
  }

  typecheck_code(code.code());

  exprt &case_expr = code.case_op();
  {
    constant_expression_contextt constant_expression_guard{*this};
    typecheck_expr(case_expr);
  }
  implicit_typecast(case_expr, switch_op_type);
  // as for static_assert: fold the constexpr calls before make_constant
  propagate_constants(case_expr, symbol_table);
  make_constant(case_expr);
}

void cpp_typecheckt::typecheck_switch(codet &code)
{
  // In addition to the C syntax, C++ also allows a declaration
  // as condition. E.g.,
  // switch(int i=...) ...

  exprt &value = to_code_switch(code).value();
  if(value.id() == ID_code)
  {
    // we shall rewrite that into
    // { int i=....; switch(i) .... }

    codet decl = to_code(value);
    typecheck_decl(decl);

    CHECK_RETURN(decl.get_statement() == ID_decl_block);
    CHECK_RETURN(decl.operands().size() == 1);

    // replace declaration by its symbol
    value = to_code_frontend_decl(to_code(to_unary_expr(decl).op())).symbol();

    keep_scoped_enumeration_switch_condition = true;
    c_typecheck_baset::typecheck_switch(code);
    keep_scoped_enumeration_switch_condition = false;

    code_blockt code_block({to_code(decl.op0()), code});
    code.swap(code_block);
  }
  else
  {
    // see implicit_typecast_arithmetic: c_typecheck_baset::typecheck_switch
    // promotes the condition right after type-checking it
    keep_scoped_enumeration_switch_condition = true;
    c_typecheck_baset::typecheck_switch(code);
    keep_scoped_enumeration_switch_condition = false;
  }
}

void cpp_typecheckt::check_default_constructor_access(
  const typet &object_type,
  const source_locationt &source_location,
  cpp_scopet *naming_scope)
{
  if(disable_access_control || naming_scope == nullptr)
    return;

  // Arrays are initialized element-wise ([dcl.init.aggr]); check the
  // element type.
  const typet *element_type = &object_type;
  while(element_type->id() == ID_array)
    element_type = &to_array_type(*element_type).element_type();

  if(element_type->id() != ID_struct_tag)
    return;

  // Resolve the tag to its definition.  During template instantiation a
  // tag may still be incomplete or not (yet) a struct; in that case there
  // is nothing to access-check here, so conservatively accept.
  const symbolt *sym =
    symbol_table.lookup(to_struct_tag_type(*element_type).get_identifier());
  if(sym == nullptr || sym->type.id() != ID_struct)
    return;

  const struct_typet &struct_type = to_struct_type(sym->type);
  if(struct_type.is_incomplete())
    return;

  // Locate the default constructor: the constructor whose only parameter
  // is the implicit `this`.  If there is none, default-initialization
  // does not select a user-provided constructor and there is nothing to
  // access-check here.
  for(const auto &comp : struct_type.components())
  {
    if(comp.type().id() != ID_code)
      continue;
    // Only the class's own constructors are candidates for selection;
    // base-class constructors appear as inherited (from_base) components
    // and are not what default-initialization of this member selects.
    if(comp.get_bool(ID_from_base))
      continue;
    const code_typet &ctor_type = to_code_type(comp.type());
    if(ctor_type.return_type().id() != ID_constructor)
      continue;
    if(ctor_type.parameters().size() != 1)
      continue;

    // Judge accessibility from the point of use (the enclosing class's
    // constructor), not from the member's own class.
    cpp_scopet *saved = cpp_scopes.current_scope_ptr;
    cpp_scopes.current_scope_ptr = naming_scope;
    const bool not_accessible = check_component_access(comp, struct_type);
    cpp_scopes.current_scope_ptr = saved;

    if(not_accessible)
    {
      error().source_location = source_location;
      error() << "default constructor of '" << to_string(*element_type)
              << "' is not accessible" << eom;
      throw 0;
    }

    return;
  }
}

/// N5008 [except.ctor]/3: if the initialization of a subobject of a class
/// object is terminated by an exception, the destructors of the subobjects
/// already initialized are invoked in reverse order.  \return the destructor
/// call for the base or member that mem-initializer \p code initializes, if
/// it has one; nothing for a virtual base (constructed only for the complete
/// object) or a delegating constructor's target (the class itself).
std::optional<codet>
cpp_typecheckt::subobject_unwind_destructor(const codet &code)
{
  const exprt &this_expr = cpp_scopes.current_scope().this_expr;
  if(
    this_expr.is_nil() || this_expr.type().id() != ID_pointer ||
    to_pointer_type(this_expr.type()).base_type().id() != ID_struct_tag)
  {
    return {};
  }
  const struct_typet &class_type = follow_tag(
    to_struct_tag_type(to_pointer_type(this_expr.type()).base_type()));
  const irept &member = code.find(ID_member);
  if(member.id() != ID_cpp_name)
    return {};
  const irep_idt base_name = to_cpp_name(member).get_base_name();
  const source_locationt &location = code.source_location();

  // a non-static data member
  if(code.find("#base_type").is_nil())
  {
    for(const auto &c : class_type.components())
    {
      if(
        c.get_base_name() != base_name || c.get_bool(ID_from_base) ||
        c.get_bool(ID_is_static) || c.get_bool(ID_is_type) ||
        c.type().id() == ID_code)
      {
        continue;
      }
      if(is_reference(c.type()) || cpp_is_pod(c.type()))
        return {};
      // [class.dtor]/5: a destructor can be invoked for a const object;
      // name the member through a non-const pointer
      typet object_type = c.type();
      for(typet *t = &object_type;; t = &to_array_type(*t).element_type())
      {
        t->remove(ID_C_constant);
        t->remove(ID_C_volatile);
        if(t->id() != ID_array)
          break;
      }
      const member_exprt member_expr{
        dereference_exprt{
          this_expr, to_pointer_type(this_expr.type()).base_type()},
        c.get_name(),
        c.type()};
      // (an unconditional cast: qualifiers are comments, ignored by ==)
      exprt object_address = typecast_exprt{
        address_of_exprt{member_expr}, pointer_type(object_type)};
      already_typechecked_exprt::make_already_typechecked(object_address);
      dereference_exprt object{object_address, object_type};
      object.add_source_location() = location;
      const bool disabled_access_control = disable_access_control;
      disable_access_control = true;
      auto destructor = cpp_destructor(location, object);
      disable_access_control = disabled_access_control;
      return destructor;
    }
  }

  // a direct non-virtual base
  for(const auto &base : class_type.bases())
  {
    if(base.get_bool(ID_virtual) || base.type().id() != ID_struct_tag)
      continue;
    const irept &base_type_hint = code.find("#base_type");
    const irep_idt base_id = to_struct_tag_type(base.type()).get_identifier();
    if(base_type_hint.is_not_nil())
    {
      if(
        base_type_hint.id() != ID_struct_tag ||
        to_struct_tag_type(static_cast<const typet &>(base_type_hint))
            .get_identifier() != base_id)
      {
        continue;
      }
    }
    else if(lookup(base_id).base_name != base_name)
      continue;
    if(cpp_is_pod(base.type()))
      return {};
    exprt cast_this = this_expr;
    make_ptr_typecast(
      cast_this,
      pointer_type(base.type()),
      /*static_virtual_base_offset=*/true,
      /*direct_base=*/true);
    cast_this.add_source_location() = location;
    already_typechecked_exprt::make_already_typechecked(cast_this);
    dereference_exprt object{cast_this, base.type()};
    object.add_source_location() = location;
    const bool disabled_access_control = disable_access_control;
    disable_access_control = true;
    auto destructor = cpp_destructor(
      location, object, /*force_direct=*/true, /*base_subobject=*/true);
    disable_access_control = disabled_access_control;
    return destructor;
  }
  return {};
}

/// N5008 [except.ctor]/3: wrap the statements of the converted constructor
/// body \p body that follow each subobject initialization carrying an
/// ID_C_unwind_destructor in `try { ... } catch(...) { destroy; throw; }`,
/// so an exception leaving a later initializer or the compound-statement
/// destroys that subobject -- the subobjects in reverse order.
void cpp_typecheckt::add_constructor_unwinding(codet &body)
{
  // initializations not at the top level of the body (those of virtual
  // bases, guarded by the most-derived flag) are not unwound here; drop
  // their unconverted copies
  std::function<void(irept &, bool)> remove_nested = [&](irept &node, bool top)
  {
    if(!top)
      node.remove(ID_C_unwind_destructor);
    for(auto &sub : node.get_sub())
      remove_nested(sub, false);
  };
  if(body.get_statement() != ID_block)
  {
    remove_nested(body, false);
    return;
  }
  for(auto &statement : to_code_block(body).statements())
  {
    for(auto &sub : statement.get_sub())
      remove_nested(sub, false);
  }
  auto &statements = to_code_block(body).statements();
  for(std::size_t i = statements.size(); i > 0; --i)
  {
    codet &initialization = statements[i - 1];
    const irept &unwind = initialization.find(ID_C_unwind_destructor);
    if(unwind.is_nil())
      continue;
    const codet original = static_cast<const codet &>(unwind);
    initialization.remove(ID_C_unwind_destructor);
    if(i == statements.size())
      continue; // nothing can throw after it
    std::optional<codet> unwind_destructor =
      subobject_unwind_destructor(original);
    if(!unwind_destructor.has_value())
      continue;
    codet destructor = std::move(*unwind_destructor);
    typecheck_code(destructor);
    code_blockt rest;
    for(std::size_t j = i; j < statements.size(); ++j)
      rest.add(std::move(statements[j]));
    statements.erase(statements.begin() + i, statements.end());
    const source_locationt &location = initialization.source_location();
    // `throw;' -- rethrows the exception being handled
    side_effect_exprt rethrow{ID_throw, empty_typet{}, location};
    code_blockt handler;
    handler.add(destructor);
    handler.add(code_expressiont{std::move(rethrow)});
    handler.add_source_location() = location;
    codet try_catch{ID_try_catch};
    try_catch.add_to_operands(std::move(rest), std::move(handler));
    try_catch.add_source_location() = location;
    statements.push_back(std::move(try_catch));
  }
}

void cpp_typecheckt::typecheck_member_initializer(codet &code)
{
  // [class.base.init], N5008 [temp.variadic]: a mem-initializer-id that is a
  // template-id (e.g. `_Tuple_impl<I+1, _Tail...>`) denotes a base class.  Its
  // non-type arguments (such as `I+1`) must be evaluated and its type packs
  // expanded -- exactly as the corresponding base-specifier, or a typedef of
  // the same id, is.  Resolving the syntactic template-id directly below (with
  // `I` still an unsubstituted name, so `I+1` unfolded) mis-binds to the
  // enclosing specialization or fails to bind, leaving the initializer
  // unconverted (it then reaches symbolic execution as a raw member_initializer
  // and aborts).  In this instantiated context the id type-checks to the
  // concrete base subobject type, so resolve it as a type and rewrite the
  // initializer to the base's unqualified name plus #base_type, mirroring an
  // implicit base initializer; the resolve below then scopes to that base.
  {
    const cpp_namet &member0 = to_cpp_name(code.find(ID_member));
    if(member0.has_template_args() && code.find("#base_type").is_nil())
    {
      const source_locationt member_loc = member0.source_location();
      const irep_idt member_base_name = member0.get_base_name();
      // Find the enclosing class's direct base whose name matches the
      // mem-initializer-id.  The base subobject's concrete type (with its
      // parameter pack already fully expanded in the base-specifier list) is
      // the authoritative type to initialise -- re-type-checking the syntactic
      // template-id here would instead bind the pack to a single element (the
      // pack is collapsed in the constructor body's template map), yielding the
      // wrong base and an arity mismatch.
      const exprt &this_e = cpp_scopes.current_scope().this_expr;
      typet base_type;
      base_type.make_nil();
      std::size_t n_matches = 0;
      if(this_e.is_not_nil() && this_e.type().id() == ID_pointer)
      {
        const typet &class_tag = to_pointer_type(this_e.type()).base_type();
        if(class_tag.id() == ID_struct_tag)
        {
          const namespacet ns(symbol_table);
          const auto &class_type = ns.follow_tag(to_struct_tag_type(class_tag));
          for(const auto &b : class_type.bases())
          {
            if(b.type().id() != ID_struct_tag)
              continue;
            const symbolt *bsym = symbol_table.lookup(
              to_struct_tag_type(b.type()).get_identifier());
            if(bsym != nullptr && bsym->base_name == member_base_name)
            {
              base_type = b.type();
              ++n_matches;
            }
          }
        }
      }
      // Only rewrite when the base is unambiguous by name.  If a class derives
      // from two specializations of the same template, the explicit template
      // arguments disambiguate and must be resolved the normal way.
      if(n_matches == 1 && base_type.id() == ID_struct_tag)
      {
        const symbolt &base_symbol =
          lookup(to_struct_tag_type(base_type).get_identifier());
        cpp_namet base_cppname(base_symbol.base_name, member_loc);
        code.add("#base_type") = base_type;
        code.add(ID_member) = base_cppname;
      }
    }
  }

  const cpp_namet &member = to_cpp_name(code.find(ID_member));

  // N5008 [temp.variadic]/9: a mem-initializer argument that is a bare
  // pack expansion of a FUNCTION parameter pack (`bound_(b...)`) stands
  // for one argument per pack element.  When the enclosing constructor
  // belongs to a partial specialization whose pack supplies the
  // parameters, typecheck_compound_declarator has already materialised
  // them -- replicated as `b$0..b$N-1` for N >= 2, or kept under the
  // plain name for a single element -- so resolve the expansion against
  // those parameters here.  Left unresolved, the still-ellipsis-marked
  // reference resolves to nil and the member is initialized from
  // nothing ("invalid implicit conversion from '' to 'struct tup'",
  // the libc++ __perfect_forward bound-args shape), dropping the body.
  {
    exprt::operandst new_ops;
    bool changed = false;
    for(const auto &op : as_const(code).operands())
    {
      const bool bare_pack_ref =
        op.id() == ID_cpp_name && op.get_bool(ID_ellipsis) &&
        op.get_sub().size() == 1 && op.get_sub().front().id() == ID_name;
      if(!bare_pack_ref)
      {
        new_ops.push_back(op);
        continue;
      }
      const std::string base =
        id2string(op.get_sub().front().get(ID_identifier));
      // collect replicated parameters base$0.. in order, or the plain one
      std::vector<irep_idt> repl;
      bool plain = false;
      for(const auto *id_ptr : cpp_scopes.current_scope().lookup(
            irep_idt{base}, cpp_scopet::RECURSIVE))
      {
        if(id_ptr->id_class == cpp_idt::id_classt::SYMBOL)
          plain = true;
      }
      if(!plain)
      {
        for(std::size_t k = 0;; ++k)
        {
          const irep_idt cand{base + "$" + std::to_string(k)};
          bool found = false;
          for(const auto *id_ptr :
              cpp_scopes.current_scope().lookup(cand, cpp_scopet::RECURSIVE))
            if(id_ptr->id_class == cpp_idt::id_classt::SYMBOL)
              found = true;
          if(!found)
            break;
          repl.push_back(cand);
        }
      }
      if(plain)
      {
        exprt one = op; // single element: the pattern itself
        one.remove(ID_ellipsis);
        new_ops.push_back(one);
        changed = true;
      }
      else if(!repl.empty())
      {
        for(const auto &r : repl)
        {
          cpp_namet nm{r, op.source_location()};
          exprt e = static_cast<const exprt &>(static_cast<irept &>(nm));
          new_ops.push_back(e);
        }
        changed = true;
      }
      else
        new_ops.push_back(op); // leave to the existing machinery
    }
    if(changed)
      code.operands() = new_ops;
  }

  // Let's first typecheck the operands.
  Forall_operands(it, code)
  {
    const bool has_array_ini = it->get_bool(ID_C_array_ini);
    typecheck_expr(*it);
    if(has_array_ini)
      it->set(ID_C_array_ini, true);
  }

  // re-read the member: it may have been rewritten just above
  // The initializer may be a data member (non-type)
  // or a parent class (type).
  // We ask for VAR only, as we get the parent classes via their
  // N5008 [class.base.init]/7: if the mem-initializer-id denotes a
  // DIRECT BASE that is an aggregate (no user-declared constructor,
  // [dcl.init.aggr]/1), the expression-list or braced-init-list
  // initializes the base subobject per [dcl.init] -- there is no
  // constructor to resolve (make_constructors only synthesizes the
  // default and copy signatures, so a one-element initializer like
  // libc++ tuple's `__tuple_leaf<_Tf>(__u)...` found "no match").
  // Non-template constructors are lowered eagerly by
  // full_member_initialization's POD-base branch; an instantiated
  // constructor TEMPLATE's initializers only pass through here.  Route
  // the initialization through cpp_constructor on the sliced base
  // lvalue: it implements the [dcl.init.general]/16.6 dispatch,
  // including C++17 aggregates with bases and C++20 parenthesized
  // aggregate initialization (P0960).  Per [class.base.init]/2 a name
  // that (also) denotes a data member initializes the member, so the
  // type probe is skipped for member names.
  if(code.find(ID_member).id() == ID_cpp_name && code.has_operands())
  {
    const cpp_namet &mem_name = to_cpp_name(code.find(ID_member));
    const exprt &this_e = cpp_scopes.current_scope().this_expr;
    if(this_e.is_not_nil() && this_e.type().id() == ID_pointer)
    {
      const typet &class_tag = to_pointer_type(this_e.type()).base_type();
      if(class_tag.id() == ID_struct_tag)
      {
        const namespacet ns(symbol_table);
        const auto &class_type = ns.follow_tag(to_struct_tag_type(class_tag));
        bool is_member_name = false;
        for(const auto &c : class_type.components())
        {
          if(
            c.get_base_name() == mem_name.get_base_name() &&
            c.type().id() != ID_code && !c.get_bool(ID_is_type))
          {
            is_member_name = true;
            break;
          }
        }
        typet named_type;
        named_type.make_nil();
        if(!is_member_name)
        {
          const std::size_t errors_before =
            get_message_handler().get_message_count(messaget::M_ERROR);
          try
          {
            sfinae_contextt sfinae_guard{*this};
            named_type = static_cast<const typet &>(code.find(ID_member));
            typecheck_type(named_type);
          }
          catch(...)
          {
            named_type.make_nil();
          }
          get_message_handler().set_message_count(
            messaget::M_ERROR, errors_before);
        }
        if(named_type.id() == ID_struct_tag)
        {
          for(const auto &b : class_type.bases())
          {
            if(
              b.type().id() != ID_struct_tag ||
              to_struct_tag_type(b.type()).get_identifier() !=
                to_struct_tag_type(named_type).get_identifier())
            {
              continue;
            }
            // [dcl.init.aggr]/1: a user-declared constructor (before
            // C++20: a user-provided one) disqualifies the aggregate.
            const auto &base_struct =
              ns.follow_tag(to_struct_tag_type(b.type()));
            // ... and no virtual functions or virtual base classes
            // ([dcl.init.aggr]/1.4) -- the vtable pointer component
            // marks both.
            bool has_user_ctor =
              base_struct.get_bool("has_template_constructor") ||
              base_struct.get_bool("has_inherited_constructor");
            for(const auto &c : base_struct.components())
            {
              if(c.get_bool(ID_is_vtptr))
              {
                has_user_ctor = true; // not an aggregate
                break;
              }
            }
            for(const auto &c : base_struct.components())
            {
              if(
                c.type().id() != ID_code || c.get_bool(ID_from_base) ||
                to_code_type(c.type()).return_type().id() != ID_constructor ||
                !constructor_prevents_aggregate(c))
              {
                continue;
              }
              has_user_ctor = true;
              break;
            }
            if(has_user_ctor)
              break; // the constructor-resolve path below handles it

            // C++17 [dcl.init]/17.6.2: before C++20 a parenthesized
            // expression-list initializes the base by a constructor only
            // (aggregate initialization from it is N5008
            // [dcl.init.general]/16.6.2.2)
            if(
              code.get_bool(ID_C_paren_init) &&
              config.cpp.cpp_standard < configt::cppt::cpp_standardt::CPP20)
            {
              break;
            }

            // N5008 [dcl.init.list]/3.2 + [dcl.init.general]/16.6.2: a
            // SINGLE initializer of the base's own type (or derived) is
            // copy-initialization -- the synthesized copy/move
            // constructor's sliced-reference initializer takes this
            // form.  The base's implicit copy constructor handles it;
            // element-wise aggregate initialization here would try to
            // convert the whole base value to the FIRST member.
            if(code.operands().size() == 1)
            {
              typet op_t = code.operands().front().type();
              if(is_reference(op_t))
                op_t = to_reference_type(op_t).base_type();
              if(
                op_t.id() == ID_struct_tag &&
                (to_struct_tag_type(op_t).get_identifier() ==
                   to_struct_tag_type(b.type()).get_identifier() ||
                 subtype_typecast(
                   ns.follow_tag(to_struct_tag_type(op_t)),
                   ns.follow_tag(to_struct_tag_type(b.type())))))
              {
                break; // constructor-resolve path performs the copy
              }
            }

            // Lower to an assignment of an
            // explicit-constructor-call from an initializer-list --
            // the same shape full_member_initialization's POD-base
            // branch emits; its typecheck applies the [dcl.init]
            // rules element-wise to the aggregate.
            typet base_t = b.type();
            base_t.remove(ID_C_base_name);
            exprt lhs_ptr("explicit-typecast", pointer_type(base_t));
            lhs_ptr.set(ID_C_direct_base_cast, true);
            lhs_ptr.copy_to_operands(exprt("cpp-this"));
            lhs_ptr.add_source_location() = code.source_location();
            dereference_exprt lhs(lhs_ptr);
            exprt rhs("explicit-constructor-call", base_t);
            exprt init_list(ID_initializer_list);
            for(const auto &op : as_const(code).operands())
              init_list.copy_to_operands(already_typechecked_exprt{op});
            rhs.add_to_operands(std::move(init_list));
            rhs.add_source_location() = code.source_location();
            code_frontend_assignt assign_code(std::move(lhs), std::move(rhs));
            assign_code.add_source_location() = code.source_location();
            codet new_code = assign_code;
            code.swap(new_code);
            typecheck_code(code);
            return;
          }
        }
      }
    }
  }

  // constructor!
  cpp_typecheck_fargst fargs;
  fargs.in_use = true;
  fargs.operands = code.operands();

  // [class.union.anon]: the members of an anonymous union (or anonymous
  // struct) are members of the enclosing class, so a constructor
  // member-initializer may name such a member directly -- e.g. std::optional
  // initialising the payload of its storage union.  The member is not a scope
  // entry of the enclosing class (only reachable through the unnamed
  // subobject), so the `resolve` below would not find it.  Detect this case
  // and build the initialization through the anonymous subobject via
  // `get_component_rec`.
  if(member.is_simple_name())
  {
    const exprt &this_e = cpp_scopes.current_scope().this_expr;
    if(this_e.is_not_nil() && this_e.type().id() == ID_pointer)
    {
      const typet &class_tag = to_pointer_type(this_e.type()).base_type();
      const irep_idt base_name = member.get_base_name();
      if(class_tag.id() == ID_struct_tag || class_tag.id() == ID_union_tag)
      {
        const namespacet ns(symbol_table);
        const auto &class_type =
          ns.follow_tag(to_struct_or_union_tag_type(class_tag));
        const auto &comps = class_type.components();
        const bool is_direct = std::any_of(
          comps.begin(),
          comps.end(),
          [&](const struct_union_typet::componentt &c)
          { return c.get_base_name() == base_name; });
        if(!is_direct && has_component_rec(class_tag, base_name, ns))
        {
          exprt deref{ID_dereference, class_tag};
          deref.copy_to_operands(this_e);
          deref.set(ID_C_lvalue, true);
          deref.add_source_location() = code.source_location();
          exprt target = get_component_rec(deref, base_name, ns);
          target.set(ID_C_lvalue, true);
          // keep the unwrapped member expression: the
          // already-typechecked wrapper below carries a nil type
          const exprt real_target = target;

          // a reference member of the anonymous struct (libc++ 21's
          // _LIBCPP_COMPRESSED_PAIR holding an `Alloc &'): bind it as a
          // reference member of the class itself is bound below
          if(is_reference(target.type()))
          {
            if(code.operands().size() != 1)
            {
              error().source_location = code.find_source_location();
              error() << " reference '" << to_string(target)
                      << "' expects one initializer" << eom;
              throw 0;
            }
            typecheck_expr(code.op0());
            reference_initializer(code.op0(), to_reference_type(target.type()));
            target.type().remove(ID_C_reference);
            code.op0().type().remove(ID_C_reference);
            side_effect_exprt assign(
              ID_assign, {target, code.op0()}, typet(), code.source_location());
            typecheck_side_effect_assignment(assign);
            code_expressiont new_code(assign);
            code.swap(new_code);
            return;
          }

          exprt::operandst wrapped_ops;
          wrapped_ops.reserve(code.operands().size());
          for(const auto &op : code.operands())
            wrapped_ops.push_back(
              op.get_bool(ID_C_array_ini) ? op : already_typechecked_exprt{op});
          already_typechecked_exprt::make_already_typechecked(target);

          auto call =
            cpp_constructor(code.source_location(), target, wrapped_ops);
          if(call.has_value())
            code.swap(call.value());
          else if(code.get_bool("#value_init"))
          {
            // N5008 [class.base.init]/7 + [dcl.init.general]/9->/8: an
            // EXPLICIT empty initializer (`member()` / `member{}`)
            // value-initializes, which for a scalar/POD member means
            // zero-initialization -- unlike the synthesized
            // default-initialization entries, which leave the member
            // indeterminate ([dcl.init.general]/7) and rightly become a
            // skip below.
            const auto zero = itanium_abi_cpp_zero_initializer(
              real_target.type(), code.source_location(), *this);
            if(zero.has_value())
            {
              // both sides are fully typechecked already; build the
              // assignment directly (the member expression is an lvalue)
              side_effect_exprt assign(
                ID_assign,
                {real_target, *zero},
                real_target.type(),
                code.source_location());
              code_expressiont new_code(assign);
              code.swap(new_code);
            }
            else
            {
              codet skip{ID_skip};
              skip.add_source_location() = code.source_location();
              code.swap(skip);
            }
          }
          else
          {
            // default-initialisation with no constructor call (POD
            // member): indeterminate value, no code
            codet skip{ID_skip};
            skip.add_source_location() = code.source_location();
            code.swap(skip);
          }
          return;
        }
      }
    }
  }

  // Access to the base-class constructor is judged from the point of use
  // ([class.base.init], [class.access.base]): the derived class whose
  // constructor performs the base-class initialization.  For an implicit
  // base initializer the resolve below scopes into the base subobject (to
  // disambiguate the constructor, see `#base_type`), which would
  // otherwise let the base's own (possibly private) constructor look
  // accessible.  Record the enclosing scope so accessibility is decided
  // from the derived class instead.
  fargs.naming_scope = &cpp_scopes.current_scope();

  // For implicit base-class initializers added by
  // `full_member_initialization`, the `cpp_namet` is the unqualified
  // base class `base_name` and resolve below would fail when the
  // enclosing class derives from two specializations of the same
  // template (e.g., `_Hashtable_ebo_helper<0, _Hash>` vs
  // `<1, _Equal>`).  `full_member_initialization` records the
  // specific base subobject's `struct_tag` type via
  // `#base_type`; if present, scope the resolve to that struct
  // (which uniquely determines the constructor we want) instead of
  // the enclosing class scope.  Restore the original scope before
  // accessing `this_expr` (which is bound to the constructor's
  // class scope, not the base subobject's scope).
  exprt symbol_expr;
  {
    cpp_save_scopet save_scope(cpp_scopes);
    if(code.find("#base_type").is_not_nil())
    {
      const typet &base_type =
        static_cast<const typet &>(code.find("#base_type"));
      if(base_type.id() == ID_struct_tag)
      {
        const irep_idt &tag = to_struct_tag_type(base_type).get_identifier();
        if(cpp_scopes.id_map.find(tag) != cpp_scopes.id_map.end())
          cpp_scopes.set_scope(tag);
      }
    }

    const irep_idt component_name = code.get("#component_name");
    const exprt &this_e = cpp_scopes.current_scope().this_expr;
    if(
      !component_name.empty() && this_e.is_not_nil() &&
      this_e.type().id() == ID_pointer)
    {
      // an initializer full_member_initialization made for a member of a
      // base class: that very component, not the result of looking up its
      // name in this class ([class.member.lookup]: it may find a member of
      // this class hiding it, or be ambiguous between subobjects)
      exprt object{ID_dereference, to_pointer_type(this_e.type()).base_type()};
      object.copy_to_operands(this_e);
      object.set(ID_C_lvalue, true);
      object.add_source_location() = code.source_location();
      exprt member_expr{ID_member};
      member_expr.set(ID_component_name, component_name);
      member_expr.add_to_operands(std::move(object));
      member_expr.add_source_location() = code.source_location();
      const bool old_value = disable_access_control;
      disable_access_control = true;
      typecheck_expr_member(member_expr);
      disable_access_control = old_value;
      symbol_expr = std::move(member_expr);
    }
    else
    {
      // We should only really resolve in qualified mode,
      // no need to look into the parent.
      // Plus, this should happen in class scope, not the scope of
      // the constructor because of the constructor arguments.
      symbol_expr = resolve(member, cpp_typecheck_resolvet::wantt::VAR, fargs);
    }
  }

  // N5008 [class.base.init]/7: a mem-initializer naming a POD BASE with an
  // expression-list (`ebo(O &&f) : T(std::forward<O>(f))' in a constructor
  // TEMPLATE, whose body is type-checked directly rather than through
  // full_member_initialization) copy-initializes -- or aggregate-initializes
  // -- the base subobject.  The resolver answers with a synthesized POD
  // "constructor" (ID_pod_constructor, a code type whose first parameter is
  // the value, not `this'); the constructor-call lowering below expects a
  // real constructor and aborted on it.  Lower to the assignment through the
  // sliced base lvalue, as full_member_initialization does.
  if(
    symbol_expr.id() == ID_pod_constructor &&
    symbol_expr.type().id() == ID_code &&
    to_code_type(symbol_expr.type()).return_type().id() == ID_struct_tag)
  {
    const typet &base_t = to_code_type(symbol_expr.type()).return_type();
    const exprt &this_e = cpp_scopes.current_scope().this_expr;
    bool is_base = false;
    if(this_e.is_not_nil() && this_e.type().id() == ID_pointer)
    {
      const typet &class_tag = to_pointer_type(this_e.type()).base_type();
      if(class_tag.id() == ID_struct_tag)
      {
        for(const auto &b : follow_tag(to_struct_tag_type(class_tag)).bases())
        {
          if(
            b.type().id() == ID_struct_tag &&
            to_struct_tag_type(b.type()).get_identifier() ==
              to_struct_tag_type(base_t).get_identifier())
          {
            is_base = true;
          }
        }
      }
    }
    // N5008 [intro.object]/8, 10: an empty base subobject has zero size and
    // may overlap other subobjects; its trivial initialization stores
    // nothing (see full_member_initialization).  Only the (already
    // type-checked) operands are evaluated.
    if(is_base && class_is_empty(follow_tag(to_struct_tag_type(base_t))))
    {
      code_blockt evaluate;
      for(const auto &op : code.operands())
        evaluate.add(code_expressiont{op});
      evaluate.add_source_location() = code.source_location();
      code.swap(evaluate);
      return;
    }
    if(is_base)
    {
      exprt lhs_ptr("explicit-typecast", pointer_type(base_t));
      lhs_ptr.set(ID_C_direct_base_cast, true);
      lhs_ptr.copy_to_operands(exprt("cpp-this"));
      lhs_ptr.add_source_location() = code.source_location();
      dereference_exprt lhs(lhs_ptr);
      exprt rhs("explicit-constructor-call", base_t);
      rhs.add_source_location() = code.source_location();
      exprt init_list(ID_initializer_list);
      init_list.operands() = code.operands();
      init_list.add_source_location() = code.source_location();
      rhs.add_to_operands(std::move(init_list));
      code_frontend_assignt assign_code(std::move(lhs), std::move(rhs));
      assign_code.add_source_location() = code.source_location();
      codet assign = std::move(assign_code);
      typecheck_code(assign);
      code.swap(assign);
      return;
    }
  }

  if(symbol_expr.type().id() == ID_code)
  {
    const code_typet &code_type = to_code_type(symbol_expr.type());

    DATA_INVARIANT(
      code_type.parameters().size() >= 1, "at least one parameter");

    // It's a parent. Call the constructor that we got.
    side_effect_expr_function_callt function_call(
      symbol_expr, {}, uninitialized_typet{}, code.source_location());
    function_call.arguments().reserve(code.operands().size() + 1);

    // we have to add 'this'
    exprt this_expr = cpp_scopes.current_scope().this_expr;
    if(this_expr.is_nil())
    {
      // Not in a class context — the member initializer can't be
      // processed (e.g., constructor from a header that failed to
      // elaborate its class scope).
      error().source_location = code.source_location();
      error() << "member initializer outside class context" << eom;
      throw 0;
    }

    // The base subobject's address.  For a VIRTUAL base this is the complete
    // object's constructor (the initializer runs under `@most_derived'), so
    // the offset is the static one of this class's own layout -- it must
    // be: the virtual pointers, through which a virtual-base offset is
    // otherwise read, are installed only after the bases are constructed.
    make_ptr_typecast(
      this_expr,
      to_pointer_type(code_type.parameters().front().type()),
      /*static_virtual_base_offset=*/true,
      /*direct_base=*/true);

    function_call.arguments().push_back(this_expr);

    for(const auto &op : as_const(code).operands())
      function_call.arguments().push_back(op);

    // Itanium C++ ABI 5.1.4: a base subobject is constructed by the
    // base-object constructor (C2): pass `false' for the hidden
    // `@most_derived' parameter of a class with virtual bases, so that it
    // neither constructs the virtual bases ([class.base.init]/13: the most
    // derived class does) nor installs complete-object virtual pointers.
    // N5008 [class.base.init]/6-7: the target of a DELEGATING constructor
    // initializes the complete class object, not a subobject: it gets the
    // delegating constructor's own `@most_derived', so that it constructs
    // the virtual bases exactly when the delegating constructor would have.
    const code_typet::parameterst &parameters = code_type.parameters();
    for(std::size_t index = 0; index < parameters.size(); ++index)
    {
      const auto &parameter = parameters[index];
      if(parameter.get_base_name() == "@most_derived")
      {
        // The flag is the last parameter: the default arguments of the
        // parameters the mem-initializer leaves out ([dcl.fct.default]/1)
        // come first.  Appended right after the written arguments, `false'
        // bound to the first defaulted parameter instead, and the flag took
        // its own default `true' -- the MSVC STL's basic_istringstream
        // constructed its basic_istream base, `basic_istream(_Mysb *, bool
        // _Isstd = false)', as a complete object, which installed the
        // virtual pointer of a complete basic_istream.
        for(std::size_t i = function_call.arguments().size(); i < index; ++i)
        {
          if(!parameters[i].has_default_value())
            break;
          exprt value = parameters[i].default_value();
          if(value.id() == ID_cpp_deferred_default_argument)
            value = typecheck_deferred_default_argument(value);
          function_call.arguments().push_back(std::move(value));
        }
        const typet &target_class =
          to_pointer_type(code_type.parameters().front().type()).base_type();
        const exprt &own_this = cpp_scopes.current_scope().this_expr;
        if(
          own_this.is_not_nil() && own_this.type().id() == ID_pointer &&
          to_pointer_type(own_this.type()).base_type() == target_class)
        {
          exprt own_flag = cpp_namet{"@most_derived"}.as_expr();
          typecheck_expr(own_flag);
          function_call.arguments().push_back(std::move(own_flag));
        }
        else
          function_call.arguments().push_back(false_exprt());
        break;
      }
    }

    // done building the expression, check the argument types
    typecheck_function_call_arguments(function_call);

    if(symbol_expr.get_bool(ID_C_not_accessible))
    {
      const irep_idt &access = symbol_expr.get(ID_C_access);
      CHECK_RETURN(
        access == ID_private || access == ID_protected ||
        access == ID_noaccess);

      if(access == ID_private || access == ID_noaccess)
      {
        error().source_location = code.find_source_location();
        error() << "constructor of '" << to_string(symbol_expr)
                << "' is not accessible" << eom;
        throw 0;
      }
    }

    code_expressiont code_expression(function_call);

    // Mark the callee as used so that do_not_typechecked processes
    // its body (e.g., base class copy constructors called from a
    // derived class copy constructor's member initializer list).
    if(symbol_expr.id() == ID_symbol)
    {
      symbolt &callee = symbol_table.get_writeable_ref(
        to_symbol_expr(symbol_expr).get_identifier());
      // Record the odr-use: this base/member constructor is invoked by the
      // initializer.  The call is lowered to an unresolved class-name
      // constructor call (resolved only at goto-conversion), so the
      // deferred-body drain's symbol-reference scan would otherwise miss it
      // and leave an explicitly-defaulted / implicitly-defined base
      // constructor uninstantiated ([temp.inst]/4).
      odr_used_by_member_initializer.insert(callee.name);
      if(callee.value.id() == ID_cpp_not_typechecked)
        callee.value.set(ID_is_used, true);
      if(callee.value.is_not_nil() && deferred_typechecking.count(callee.name))
      {
        add_method_body(&callee);
      }
    }

    code.swap(code_expression);
  }
  else
  {
    // a reference member
    if(
      symbol_expr.id() == ID_dereference &&
      to_dereference_expr(symbol_expr).pointer().id() == ID_member &&
      symbol_expr.get_bool(ID_C_implicit))
    {
      // treat references as normal pointers
      exprt tmp = to_dereference_expr(symbol_expr).pointer();
      symbol_expr.swap(tmp);
    }

    // an empty potentially-overlapping member (get_component), at its
    // offset: it is initialized as a class object, by its constructor
    // ([class.base.init]/7); a trivial one stores nothing, as the class has
    // no subobjects ([class.copy.ctor]/14), only the operands are evaluated
    // (the store of its one byte could overwrite the object it overlaps)
    if(symbol_expr.get_bool("#potentially_overlapping_member"))
    {
      const source_locationt location = code.source_location();
      exprt::operandst operands = code.operands();
      std::optional<codet> initialization;
      if(!cpp_is_pod(symbol_expr.type()))
      {
        exprt::operandst wrapped;
        for(const auto &op : operands)
          wrapped.push_back(already_typechecked_exprt{op});
        initialization = cpp_constructor(location, symbol_expr, wrapped);
      }
      if(!initialization.has_value())
      {
        // only operands with side effects: reading the source object of a
        // copy, itself an empty class object, can go past the end of its
        // enclosing object (an empty base subobject is laid out at the end)
        code_blockt evaluate;
        for(const auto &op : operands)
        {
          if(has_subexpr(op, ID_side_effect))
            evaluate.add(code_expressiont{op});
        }
        evaluate.add_source_location() = location;
        initialization = std::move(evaluate);
      }
      code.swap(*initialization);
      return;
    }

    if(symbol_expr.id() == ID_symbol && symbol_expr.type().id() != ID_code)
    {
      // maybe the name of the member collides with a parameter of the
      // constructor
      const exprt &this_e = cpp_scopes.current_scope().this_expr;
      if(this_e.is_nil() || this_e.type().id() != ID_pointer)
      {
        error().source_location = code.source_location();
        error() << "member initializer outside class context" << eom;
        throw 0;
      }
      exprt dereference(
        ID_dereference, to_pointer_type(this_e.type()).base_type());
      dereference.copy_to_operands(this_e);
      cpp_typecheck_fargst deref_fargs;
      deref_fargs.add_object(dereference);

      {
        // N5008 [class.base.init]/2: the mem-initializer-id is looked up
        // in the scope of the CONSTRUCTOR'S CLASS (so the data member
        // wins over a same-named constructor parameter).  The scope of
        // an INSTANTIATED member function template records no
        // class_identifier (its parent chain goes through the template
        // scope), and blindly indexing id_map with the empty id inserts
        // and dereferences a null scope pointer.  Derive the class scope
        // from `this` instead, and fall back to the current scope's
        // class_identifier only when set.
        cpp_save_scopet cpp_saved_scope(cpp_scopes);
        // Prefer the class named by `this`: for an instantiated member
        // function template the scope's class_identifier records the
        // member's template-instance scope (not present in id_map under
        // that spelling), while the tag type of `this` names the class
        // symbol whose scope is registered.
        irep_idt class_id;
        {
          const typet &class_tag = to_pointer_type(this_e.type()).base_type();
          if(class_tag.id() == ID_struct_tag || class_tag.id() == ID_union_tag)
            class_id = to_tag_type(class_tag).get_identifier();
        }
        if(
          class_id.empty() ||
          cpp_scopes.id_map.find(class_id) == cpp_scopes.id_map.end())
        {
          const irep_idt fallback_id =
            cpp_scopes.current_scope().class_identifier;
          if(
            !fallback_id.empty() &&
            cpp_scopes.id_map.find(fallback_id) != cpp_scopes.id_map.end())
          {
            class_id = fallback_id;
          }
        }
        auto scope_it = cpp_scopes.id_map.find(class_id);
        if(scope_it == cpp_scopes.id_map.end())
        {
          // Class scopes are keyed by the class symbol's name; a tag
          // identifier carries a `tag-` prefix on the base name --
          // strip it (mirroring the naming convention in
          // instantiate_template's `"tag-" + base_name`).
          const std::string cid = id2string(class_id);
          const auto pos = cid.rfind("tag-");
          if(pos != std::string::npos)
            scope_it =
              cpp_scopes.id_map.find(cid.substr(0, pos) + cid.substr(pos + 4));
        }
        if(scope_it == cpp_scopes.id_map.end() || scope_it->second == nullptr)
        {
          error().source_location = code.source_location();
          error() << "failed to find class scope of member initializer" << eom;
          throw 0;
        }
        cpp_scopes.go_to(*scope_it->second);
        symbol_expr =
          resolve(member, cpp_typecheck_resolvet::wantt::VAR, deref_fargs);
      }

      if(
        symbol_expr.id() == ID_dereference &&
        to_dereference_expr(symbol_expr).pointer().id() == ID_member &&
        symbol_expr.get_bool(ID_C_implicit))
      {
        // treat references as normal pointers
        exprt tmp = to_dereference_expr(symbol_expr).pointer();
        symbol_expr.swap(tmp);
      }
    }

    // A member of a virtual base is reached through the object's
    // virtual-base offset ([class.mi]/4, Itanium C++ ABI 2.4): `*(B *)((char
    // *)this + offset)'.  Such initializers name the component directly
    // (#component_name, the default member initializers of a virtual base
    // applied by its most derived class, full_member_initialization).
    const bool virtual_base_member =
      symbol_expr.id() == ID_member &&
      to_member_expr(symbol_expr).op().id() == ID_dereference &&
      !code.get("#component_name").empty();
    if(
      symbol_expr.id() == ID_member &&
      to_member_expr(symbol_expr).op().id() == ID_dereference &&
      (to_dereference_expr(to_member_expr(symbol_expr).op()).pointer() ==
         cpp_scopes.current_scope().this_expr ||
       virtual_base_member))
    {
      if(is_reference(symbol_expr.type()))
      {
        // it's a reference member
        if(code.operands().size() != 1)
        {
          error().source_location = code.find_source_location();
          error() << " reference '" << to_string(symbol_expr)
                  << "' expects one initializer" << eom;
          throw 0;
        }

        reference_initializer(
          code.op0(), to_reference_type(symbol_expr.type()));

        // assign the pointers
        symbol_expr.type().remove(ID_C_reference);
        symbol_expr.set(ID_C_lvalue, true);
        code.op0().type().remove(ID_C_reference);

        side_effect_exprt assign(
          ID_assign,
          {symbol_expr, code.op0()},
          typet(),
          code.source_location());
        typecheck_side_effect_assignment(assign);
        code_expressiont new_code(assign);
        code.swap(new_code);
      }
      else
      {
        // it's a data member
        already_typechecked_exprt::make_already_typechecked(symbol_expr);

        // A member initializer of the form `m{}` (an empty
        // brace-or-equal-initializer) value-initializes the member
        // ([dcl.init]/[class.base.init]).  It arrives here as a single
        // empty initializer_list operand; treating it as "no operands"
        // routes it through the value-initialization path below (default
        // constructor for a class type, zero-initialization for a POD),
        // instead of assigning an uninitialized temporary.
        if(
          code.operands().size() == 1 &&
          code.op0().id() == ID_initializer_list &&
          code.op0().operands().empty())
        {
          code.operands().clear();
        }

        // [class.base.init]/7: a braced member initializer
        // list-initializes the member, so [over.match.list]/1 applies:
        // only a viable initializer-list constructor receives the
        // braced-init-list as a single argument (phase 1); otherwise
        // the ELEMENTS of the list are the constructor arguments
        // (phase 2).  The block-scope declaration path (convert_
        // initializer) already implements this two-phase selection;
        // here the raw list (whose elements type-check only against a
        // target) reached overload resolution whole and untyped, so
        // every constructor candidate tied: an NSDMI such as
        // `shared_ptrt nothing{0};` with {shared_ptrt&&, nullptr_t}
        // constructors reported a bogus ambiguity.
        {
          const exprt &inner_se =
            symbol_expr.id() == ID_already_typechecked
              ? to_already_typechecked_expr(symbol_expr).get_expr()
              : symbol_expr;
          // The parser delivers the clauses of a braced mem-initializer
          // `ops{a, b}' as separate operands (#braced_init); for a
          // class with a viable initializer-list constructor they form
          // one braced-init-list argument (phase 1): `std::vector<E>
          // ops{a, b}' with class-type elements selected no constructor
          // (the iterator-pair template was tried with E, E).
          // N5008 [dcl.init.list]/3.8: `m{v}' for an enumeration with a
          // fixed underlying type (the MSVC STL's _Fs_file:
          // `_Raw{reinterpret_cast<intptr_t>(_Handle)}')
          if(code.get_bool(ID_C_braced_init) && code.operands().size() == 1)
          {
            list_initialize_fixed_enum(code.op0(), inner_se.type());
          }
          if(
            code.get_bool(ID_C_braced_init) &&
            inner_se.type().id() == ID_struct_tag &&
            !cpp_is_pod(inner_se.type()))
          {
            exprt init_list{ID_initializer_list};
            init_list.operands() = code.operands();
            init_list.add_source_location() = code.source_location();
            init_list.set(ID_C_direct_list_init, true);
            if(has_viable_init_list_constructor(inner_se.type(), init_list))
            {
              code.operands().clear();
              code.add_to_operands(std::move(init_list));
            }
          }
          // N5008 [dcl.init.list]/3.4, [dcl.init.aggr]/4: an ARRAY
          // member list-initialized from a braced list -- a default member
          // initializer `pr tbl[2] = {{'^', t}, {'$', u}};' (libstdc++'s
          // regex _ScannerBase::_M_token_tbl) -- is aggregate-initialized
          // from the list's clauses, the representation a braced
          // mem-initializer `tbl{...}' already arrives in
          if(
            code.operands().size() == 1 &&
            code.op0().id() == ID_initializer_list &&
            inner_se.type().id() == ID_array)
          {
            exprt::operandst elements = code.op0().operands();
            code.operands() = std::move(elements);
          }
          // (not for `h({true})': N5008 [dcl.init.general]/16.6.2, the
          // parenthesized expression-list has one argument, the
          // braced-init-list -- std::stack<bool>'s `record_events({true})',
          // CBMC's own goto_symex_statet, dog-fooding)
          else if(
            code.operands().size() == 1 &&
            code.op0().id() == ID_initializer_list &&
            !code.get_bool(ID_C_paren_init) &&
            inner_se.type().id() == ID_struct_tag &&
            !cpp_is_pod(inner_se.type()) &&
            !has_viable_init_list_constructor(inner_se.type(), code.op0()))
          {
            exprt::operandst elements = code.op0().operands();
            for(auto &element : elements)
            {
              // a call that is resolved already (typed, its callee no longer
              // a name) has converted arguments: an rvalue bound to `T &&'
              // is an xvalue now, and type-checking it again bound it once
              // more ("invalid implicit conversion from 'T &' to 'T &&'" for
              // a default member initializer `holder h{make(tag{3})};',
              // CBMC's own smt2_incremental_decision_procedure.cpp,
              // dog-fooding)
              const bool resolved_call =
                element.id() == ID_side_effect &&
                element.get(ID_statement) == ID_function_call &&
                to_side_effect_expr_function_call(element).function().id() !=
                  ID_cpp_name &&
                element.type().is_not_nil() && !element.type().id().empty();
              if(!resolved_call)
                typecheck_expr(element);
            }
            code.operands() = std::move(elements);
          }
        }

        // For default-initialization of a class-type member (no explicit
        // initializer), the selected default constructor must be
        // accessible in this constructor's context ([class.base.init]/9.3,
        // [class.access.base]).  cpp_constructor resolves the member's
        // constructor in the member's own class scope, which would let a
        // private/inaccessible default constructor pass, so check here
        // from the enclosing class (the point of use).
        if(code.operands().empty())
        {
          const exprt &inner =
            symbol_expr.id() == ID_already_typechecked
              ? to_already_typechecked_expr(symbol_expr).get_expr()
              : symbol_expr;
          check_default_constructor_access(
            inner.type(), code.source_location(), fargs.naming_scope);
        }

        // Operands were already typechecked above; wrap them to prevent
        // cpp_constructor from typechecking them again.  Don't wrap
        // array-ini operands: they are used directly (not re-typechecked)
        // and the wrapper would break array indexing.
        exprt::operandst wrapped_ops;
        wrapped_ops.reserve(code.operands().size());
        for(const auto &op : code.operands())
        {
          if(op.get_bool(ID_C_array_ini))
            wrapped_ops.push_back(op);
          else
            wrapped_ops.push_back(already_typechecked_exprt{op});
        }

        // N5008 [dcl.init.general]/16.6.2.2 (C++20 parenthesized
        // aggregate initialization): a MEMBER of aggregate class type
        // initialized with a parenthesized expression-list and no
        // viable constructor is initialized element-wise, as the braced
        // form ([dcl.init.aggr]/3).  Try that BEFORE constructor
        // resolution, which otherwise hard-errors converting the whole
        // list to the member's type ("invalid implicit conversion from
        // 'signed int' to 'struct tup'" -- the libc++
        // __perfect_forward bound-args member).  Restricted to
        // aggregates ([dcl.init.aggr]/1: no user-declared constructor)
        // and skipped for a single same/derived-type operand, which is
        // copy-initialization ([dcl.init.general]/16.6.2).
        // C++17 [dcl.init]/17.6.2: before C++20 only a constructor takes a
        // parenthesized expression-list
        const bool parenthesized = code.get_bool(ID_C_paren_init);
        std::optional<codet> agg_call;
        if(
          !wrapped_ops.empty() &&
          (!parenthesized ||
           config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP20))
        {
          exprt &inner_a =
            symbol_expr.id() == ID_already_typechecked
              ? to_already_typechecked_expr(symbol_expr).get_expr()
              : symbol_expr;
          if(inner_a.type().id() == ID_struct_tag)
          {
            const struct_typet &mt =
              follow_tag(to_struct_tag_type(inner_a.type()));
            bool has_user_ctor = mt.get_bool("has_template_constructor") ||
                                 mt.get_bool("has_inherited_constructor");
            for(const auto &c : mt.components())
            {
              if(
                c.type().id() == ID_code && !c.get_bool(ID_from_base) &&
                to_code_type(c.type()).return_type().id() == ID_constructor &&
                constructor_prevents_aggregate(c))
              {
                has_user_ctor = true;
                break;
              }
            }
            bool copyish = false;
            if(wrapped_ops.size() == 1)
            {
              const exprt &op0 =
                wrapped_ops.front().id() == ID_already_typechecked
                  ? to_already_typechecked_expr(wrapped_ops.front()).get_expr()
                  : wrapped_ops.front();
              typet ot = op0.type();
              if(is_reference(ot))
                ot = to_reference_type(ot).base_type();
              if(
                ot.id() == ID_struct_tag &&
                (to_struct_tag_type(ot).get_identifier() ==
                   to_struct_tag_type(inner_a.type()).get_identifier() ||
                 subtype_typecast(follow_tag(to_struct_tag_type(ot)), mt)))
                copyish = true;
              // N5008 [dcl.init.general]/16.6.2: `m({1, 2})' initializes m
              // by its copy/move constructor from a braced temporary, it is
              // not the parenthesized aggregate initialization `m(1, 2)'
              if(op0.id() == ID_initializer_list)
                copyish = true;
            }
            if(!has_user_ctor && !copyish)
            {
              exprt init_list{ID_initializer_list};
              init_list.operands() = wrapped_ops;
              init_list.add_source_location() = code.source_location();
              const typet member_type = inner_a.type();
              const std::size_t errors_before =
                get_message_handler().get_message_count(messaget::M_ERROR);
              std::optional<exprt> agg;
              try
              {
                // a probe: another initialization applies if this fails
                sfinae_contextt sfinae_guard{*this};
                agg = braced_return_aggregate_value(member_type, init_list);
              }
              catch(...)
              {
                agg.reset();
              }
              get_message_handler().set_message_count(
                messaget::M_ERROR, errors_before);
              if(agg.has_value())
              {
                exprt member_lval = inner_a;
                member_lval.type().set(ID_C_constant, false);
                member_lval.set(ID_C_lvalue, true);
                // N5008 [class.base.init]/7, [dcl.init.aggr]/4: the member
                // is INITIALIZED from the aggregate value, which is not an
                // assignment -- the class's operator= (deleted for a class
                // with a reference member, [class.copy.assign]/7) does not
                // take part, and a reference member binds
                exprt value = *agg;
                value.visit_post(
                  [](exprt &e)
                  {
                    if(e.id() == ID_already_typechecked)
                    {
                      exprt inner = to_already_typechecked_expr(e).get_expr();
                      e.swap(inner);
                    }
                  });
                code_assignt initialization{
                  member_lval,
                  typecast_exprt::conditional_cast(value, member_lval.type())};
                initialization.add_source_location() = code.source_location();
                agg_call = initialization;
              }
            }
          }
        }

        auto call = agg_call.has_value() ? agg_call
                                         : cpp_constructor(
                                             code.source_location(),
                                             symbol_expr,
                                             wrapped_ops,
                                             parenthesized);

        if(call.has_value())
          code.swap(call.value());
        else if(wrapped_ops.empty())
        {
          // Value-initialization of a POD member: zero-initialize.
          // symbol_expr is wrapped in already_typechecked_exprt, so
          // get the inner expression for the actual type.
          exprt &inner = symbol_expr.id() == ID_already_typechecked
                           ? to_already_typechecked_expr(symbol_expr).get_expr()
                           : symbol_expr;
          auto zero = itanium_abi_cpp_zero_initializer(
            inner.type(), code.source_location(), *this);
          if(zero.has_value())
          {
            inner.type().set(ID_C_constant, false);
            inner.set(ID_C_lvalue, true);
            // Per [dcl.init.general]/9.2 value-initialization of an array is
            // applied element-wise; a direct assignment to an array is
            // not permitted by [expr.assign].  Emit element-wise
            // zero-assignments so that type-check succeeds.
            if(inner.type().id() == ID_array)
            {
              // the elements of an array of arrays (`_Elem _Data[100][2]'
              // in the MSVC STL's _Digit_pair_table, `: _Data{}') are
              // arrays too: zero them element-wise in turn
              const source_locationt &loc = code.source_location();
              code_blockt block;
              std::function<bool(const exprt &)> zero_elements =
                [&](const exprt &array) -> bool
              {
                const auto &array_type = to_array_type(array.type());
                exprt tmp_size = array_type.size();
                make_constant_index(tmp_size);
                mp_integer s;
                if(
                  tmp_size.id() != ID_constant ||
                  to_integer(to_constant_expr(tmp_size), s))
                {
                  return false;
                }
                const typet &element_type = array_type.element_type();
                std::optional<exprt> elem_zero;
                if(element_type.id() != ID_array)
                {
                  elem_zero =
                    itanium_abi_cpp_zero_initializer(element_type, loc, *this);
                  if(!elem_zero.has_value())
                    return false;
                }
                for(mp_integer i = 0; i < s; ++i)
                {
                  index_exprt element{array, from_integer(i, c_index_type())};
                  element.add_source_location() = loc;
                  element.set(ID_C_lvalue, true);
                  if(element_type.id() == ID_array)
                  {
                    if(!zero_elements(element))
                      return false;
                    continue;
                  }
                  side_effect_expr_assignt elem_assign(
                    element, *elem_zero, typet(), loc);
                  typecheck_side_effect_assignment(elem_assign);
                  block.add(code_expressiont{elem_assign});
                }
                return true;
              };
              if(zero_elements(inner))
              {
                code.swap(block);
                return;
              }
              // Fall through to skip if size not constant or no
              // element zero initializer.
              auto source_location = code.source_location();
              code = code_skipt();
              code.add_source_location() = source_location;
            }
            else
            {
              side_effect_expr_assignt assign(
                inner, *zero, typet(), code.source_location());
              typecheck_side_effect_assignment(assign);
              code_expressiont new_code(std::move(assign));
              code.swap(new_code);
            }
          }
          else
          {
            auto source_location = code.source_location();
            code = code_skipt();
            code.add_source_location() = source_location;
          }
        }
        else
        {
          auto source_location = code.source_location();
          code = code_skipt();
          code.add_source_location() = source_location;
        }
      }
    }
    else
    {
      error().source_location = code.find_source_location();
      error() << "invalid member initializer '" << to_string(symbol_expr) << "'"
              << eom;
      throw 0;
    }
  }
}

/// N5008 [stmt.ambig]/1: a statement `T(x);` that can be a declaration is a
/// declaration.  The parser decides only for a name it KNOWS to be a type;
/// a nested class declared later in the class body ([class.mem.general]/9.1:
/// a member function body is a complete-class context -- libstdc++ 16's
/// `__location_type (__trans_tmp_3);` in _Hashtable::find) is unknown to it
/// and parsed as a call.  When the "function" is an unqualified name that
/// resolves to a type and the single "argument" is an unqualified name that
/// resolves to nothing, rewrite the statement into the declaration `T x;`.
bool cpp_typecheckt::expression_statement_is_declaration(codet &code)
{
  if(
    code.operands().size() != 1 || code.op0().id() != ID_side_effect ||
    to_side_effect_expr(code.op0()).get_statement() != ID_function_call)
  {
    return false;
  }
  const auto &call = to_side_effect_expr_function_call(code.op0());
  if(call.function().id() != ID_cpp_name || call.arguments().size() != 1)
    return false;
  const exprt &argument = call.arguments().front();
  if(argument.id() != ID_cpp_name)
    return false;
  const cpp_namet &type_name = to_cpp_name(call.function());
  const cpp_namet &object_name = to_cpp_name(argument);
  if(
    type_name.get_sub().size() != 1 ||
    type_name.get_sub().front().id() != ID_name ||
    object_name.get_sub().size() != 1 ||
    object_name.get_sub().front().id() != ID_name)
  {
    return false;
  }
  // the argument must not name anything, the function must name a type
  {
    cpp_typecheck_fargst fargs;
    const exprt object =
      resolve(object_name, cpp_typecheck_resolvet::wantt::BOTH, fargs, false);
    if(object.is_not_nil())
      return false;
    const exprt type =
      resolve(type_name, cpp_typecheck_resolvet::wantt::TYPE, fargs, false);
    if(type.is_nil() || type.id() != ID_type)
      return false;
  }
  cpp_declarationt declaration;
  declaration.type() =
    static_cast<const typet &>(static_cast<const irept &>(type_name));
  cpp_declaratort declarator;
  declarator.name() = object_name;
  declarator.type().make_nil();
  declarator.value().make_nil();
  declarator.add_source_location() = argument.source_location();
  declaration.declarators().push_back(std::move(declarator));
  declaration.add_source_location() = code.source_location();
  code = codet{ID_decl, {std::move(declaration)}};
  return true;
}

/// N5008 [stmt.ambig]/1-2: `T(x)(args);` is a declaration only if T is a
/// type-name.  For a template-id `f<A>' whose template-name the parser does
/// not know (it records only type-like names) it parses a declaration of x,
/// direct-initialized from args; when f names function templates only, the
/// statement is the expression statement `f<A>(x)(args);' (std::__invoke's
/// `std::forward<_Fn>(__fn)(std::forward<_Args>(__args)...);').  The parser
/// marks the parenthesized declarator-id, without which (`f<A> x(args);')
/// it would be no expression.
bool cpp_typecheckt::declaration_statement_is_expression(codet &code)
{
  if(code.operands().size() != 1 || code.op0().id() != ID_cpp_declaration)
    return false;
  const cpp_declarationt &declaration = to_cpp_declaration(code.op0());
  if(
    declaration.is_typedef() || declaration.declarators().size() != 1 ||
    !declaration.storage_spec().is_empty() ||
    declaration.type().id() != ID_cpp_name)
  {
    return false;
  }
  const cpp_declaratort &declarator = declaration.declarators().front();
  const cpp_namet &object_name = declarator.name();
  if(
    !object_name.get_bool("#parenthesized_declarator_id") ||
    !object_name.is_simple_name() || declarator.type().is_not_nil() ||
    declarator.value().is_not_nil())
  {
    return false;
  }
  const irept &init_args = declarator.find("init_args");
  const cpp_namet &function_name =
    to_cpp_name(static_cast<const irept &>(declaration.type()));
  // a template-id, possibly qualified (`std::forward<F>')
  const auto &sub = function_name.get_sub();
  if(
    sub.size() < 2 || sub.back().id() != ID_template_args ||
    sub[sub.size() - 2].id() != ID_name)
  {
    return false;
  }
  for(std::size_t i = 0; i + 2 < sub.size(); ++i)
  {
    if(sub[i].id() != ID_name && sub[i].id() != ID_scope_resolution)
      return false;
  }
  // every template the name denotes is a function template
  {
    cpp_scopet::id_sett ids;
    {
      cpp_save_scopet saved_scope{cpp_scopes};
      irep_idt base_name;
      cpp_template_args_non_tct template_args;
      try
      {
        // an unknown qualifier is no function template: no diagnostic
        sfinae_contextt sfinae_guard{*this};
        cpp_typecheck_resolvet resolver{*this};
        cpp_scopet &scope =
          resolver.resolve_scope(function_name, base_name, template_args);
        ids = scope.lookup(
          base_name,
          function_name.is_qualified() ? cpp_scopet::QUALIFIED
                                       : cpp_scopet::RECURSIVE);
      }
      catch(...)
      {
        return false;
      }
    }
    if(ids.empty())
      return false;
    for(const auto *id : ids)
    {
      if(id->id_class != cpp_idt::id_classt::TEMPLATE)
        return false;
      const symbolt *symbol = symbol_table.lookup(id->identifier);
      if(
        symbol == nullptr || symbol->type.id() != ID_cpp_declaration ||
        to_cpp_declaration(symbol->type).is_class_template() ||
        to_cpp_declaration(symbol->type).is_template_alias())
      {
        return false;
      }
      const auto &template_declarators =
        to_cpp_declaration(symbol->type).declarators();
      if(
        template_declarators.size() != 1 ||
        template_declarators.front().type().id() != ID_function_type)
      {
        return false;
      }
    }
  }
  const source_locationt location = code.source_location();
  exprt object =
    static_cast<const exprt &>(static_cast<const irept &>(object_name));
  object.remove("#parenthesized_declarator_id");
  exprt call = side_effect_expr_function_callt{
    static_cast<const exprt &>(static_cast<const irept &>(function_name)),
    {std::move(object)},
    typet{},
    location};
  // `(x)(args)': the declarator's initializer, if any, is the argument list
  // of a call of the result
  if(init_args.is_not_nil())
  {
    exprt::operandst arguments;
    for(const auto &argument : init_args.get_sub())
      arguments.push_back(static_cast<const exprt &>(argument));
    call = side_effect_expr_function_callt{
      std::move(call), std::move(arguments), typet{}, location};
  }
  code_expressiont expression_statement{std::move(call)};
  expression_statement.add_source_location() = location;
  code.swap(expression_statement);
  return true;
}

/// N5008 [stmt.dcl]/3: the dynamic initialization of a block-scope
/// variable with static storage duration is performed the first time control
/// passes through its declaration; if it exits by an exception, it is not
/// complete and is tried again the next time.  Guard \p initialization by a
/// flag of static storage duration (zero-initialized, [basic.start.static]/2)
/// set once it completes.
codet cpp_typecheckt::static_local_initialization(
  const symbolt &symbol,
  const codet &initialization)
{
  symbolt guard_symbol;
  guard_symbol.name = id2string(symbol.name) + "$initialized";
  guard_symbol.base_name = id2string(symbol.base_name) + "$initialized";
  guard_symbol.type = bool_typet{};
  guard_symbol.value = false_exprt{};
  guard_symbol.mode = symbol.mode;
  guard_symbol.module = symbol.module;
  guard_symbol.location = symbol.location;
  guard_symbol.is_static_lifetime = true;
  guard_symbol.is_lvalue = true;
  guard_symbol.is_file_local = true;
  const symbol_exprt guard = guard_symbol.symbol_expr();
  symbol_table.insert(std::move(guard_symbol));

  code_blockt first_pass;
  first_pass.add(initialization);
  first_pass.add(code_frontend_assignt{guard, true_exprt{}});
  code_ifthenelset guarded{not_exprt{guard}, std::move(first_pass)};
  guarded.add_source_location() = symbol.location;
  return std::move(guarded);
}

/// N5008 [expr.const]/6, [basic.start.static]/2: is \p expr, simplified, a
/// constant initializer -- built from constants, string literals and the
/// addresses of objects with static storage duration and of functions?
bool cpp_typecheckt::is_static_constant_initializer(const exprt &expr) const
{
  if(expr.is_constant() || expr.id() == ID_string_constant || expr.is_nil())
    return true;
  if(expr.id() == ID_address_of)
  {
    const exprt &object = to_address_of_expr(expr).object();
    const exprt *root = &object;
    while(root->id() == ID_member || root->id() == ID_index)
    {
      if(root->id() == ID_index && !to_index_expr(*root).index().is_constant())
        return false;
      root = &to_multi_ary_expr(*root).op0();
    }
    if(root->id() == ID_string_constant)
      return true;
    if(root->id() != ID_symbol)
      return false;
    const symbolt *symbol =
      symbol_table.lookup(to_symbol_expr(*root).get_identifier());
    return symbol != nullptr &&
           (symbol->is_static_lifetime || symbol->type.id() == ID_code);
  }
  if(
    expr.id() == ID_struct || expr.id() == ID_array || expr.id() == ID_union ||
    expr.id() == ID_typecast || expr.id() == ID_array_of)
  {
    for(const auto &op : expr.operands())
      if(!is_static_constant_initializer(op))
        return false;
    return true;
  }
  return false;
}

void cpp_typecheckt::typecheck_decl(codet &code)
{
  if(code.operands().size() != 1)
  {
    error().source_location = code.find_source_location();
    error() << "declaration expected to have one operand" << eom;
    throw 0;
  }

  PRECONDITION(code.op0().id() == ID_cpp_declaration);

  if(declaration_statement_is_expression(code))
  {
    typecheck_code(code);
    return;
  }

  cpp_declarationt &declaration = to_cpp_declaration(code.op0());

  typet &type = declaration.type();

  bool is_typedef = declaration.is_typedef(); // NOLINT(readability/identifiers)

  if(declaration.declarators().empty() || !has_auto(type))
  {
    // C++17 CTAD: if the type is a class template name without
    // template arguments, try to deduce from constructor arguments.
    bool ctad_done = false;
    if(type.id() == ID_cpp_name && !declaration.declarators().empty())
    {
      const auto &declarator = declaration.declarators().front();
      // Collect init arguments from either init_args (parenthesized)
      // or initializer_list value (brace init)
      const irept &init_args = declarator.find("init_args");
      const exprt &value =
        static_cast<const exprt &>(declarator.find(ID_value));
      std::vector<exprt> ctad_args;
      bool copy_initialization = false;
      if(init_args.get_sub().size() > 0)
      {
        for(const auto &a : init_args.get_sub())
          ctad_args.push_back(static_cast<const exprt &>(a));
      }
      else if(
        value.is_not_nil() && value.id() == ID_initializer_list &&
        !value.operands().empty())
      {
        for(const auto &a : value.operands())
          ctad_args.push_back(a);
      }
      else if(value.is_not_nil() && value.id() != ID_initializer_list)
      {
        // N5008 [over.match.class.deduct]/5, [dcl.init.general]/16: for
        // `S s = e;' the initializer is the single expression e
        // (copy-initialization), e.g. the copy deduction candidate deduces
        // span<char> from `span __to = _M_unused();' (libstdc++'s
        // _Sink::_M_write)
        ctad_args.push_back(value);
        copy_initialization = true;
      }
      if(!ctad_args.empty())
      {
        if(
          auto deduced = deduce_class_template_arguments(
            to_cpp_name(static_cast<const irept &>(type)),
            ctad_args,
            copy_initialization,
            init_args.get_sub().empty() && value.is_not_nil() &&
              value.id() == ID_initializer_list))
        {
          type = *deduced;
          ctad_done = true;
        }
      }
    }
    if(!ctad_done)
    {
      // N5008 [temp.inst]/2: naming a class template specialization in a
      // declaration of pointers or references to it (`X<int> *p') does not
      // instantiate it (see convert_non_template_declaration)
      const bool old_skip = skip_typechecking_elaborate;
      if(!declarators_require_complete_type(declaration))
        skip_typechecking_elaborate = true;
      try
      {
        typecheck_type(type);
      }
      catch(...)
      {
        skip_typechecking_elaborate = old_skip;
        throw;
      }
      skip_typechecking_elaborate = old_skip;
    }
  }

  CHECK_RETURN(type.is_not_nil());

  if(
    declaration.declarators().empty() &&
    ((type.id() == ID_struct_tag &&
      follow_tag(to_struct_tag_type(type)).get_bool(ID_C_is_anonymous)) ||
     (type.id() == ID_union_tag &&
      follow_tag(to_union_tag_type(type)).get_bool(ID_C_is_anonymous)) ||
     type.get_bool(ID_C_is_anonymous)))
  {
    if(type.id() != ID_union_tag)
    {
      error().source_location = code.find_source_location();
      error() << "declaration statement does not declare anything" << eom;
      throw 0;
    }

    code = convert_anonymous_union(declaration);
    return;
  }

  // mark as 'already typechecked'
  already_typechecked_typet::make_already_typechecked(type);

  codet new_code(ID_decl_block);
  new_code.reserve_operands(declaration.declarators().size());

  // Do the declarators (if any)
  for(auto &declarator : declaration.declarators())
  {
    cpp_declarator_convertert cpp_declarator_converter(*this);
    cpp_declarator_converter.is_typedef =
      is_typedef; // NOLINT(readability/identifiers)

    const symbolt &symbol =
      cpp_declarator_converter.convert(declaration, declarator);

    if(is_typedef)
      continue;

    if(!symbol.is_type && !symbol.is_extern && symbol.type.id() == ID_empty)
    {
      error().source_location = symbol.location;
      error() << "void-typed symbol not permitted" << eom;
      throw 0;
    }

    // a constexpr object of class type is initialized from its constant
    // value when that can be computed (see record_constexpr_object_value)
    if(declaration.storage_spec().is_constexpr())
    {
      record_constexpr_object_value(symbol, declarator);
      // the recorded constant is the initializer; the constructor arguments
      // it was computed from are consumed
      if(symbol.value.id() == ID_struct)
        declarator.remove(ID_init_args);
    }

    code_frontend_declt decl_statement(cpp_symbol_expr(symbol));
    decl_statement.add_source_location() = symbol.location;

    // N5008 [stmt.dcl]/3, [basic.start.static]/2: a block-scope variable
    // with static storage duration whose initializer is not a constant is
    // initialized the first time control passes through its declaration,
    // where `this' and the parameters are those of that call.  As a symbol
    // value, __CPROVER_initialize evaluated it at program start (libstdc++'s
    // `static auto __nul = _M_translator._M_translate('\\0');' in
    // _AnyMatcher::operator() dereferenced an undefined `this').
    if(
      symbol.is_static_lifetime && symbol.value.is_not_nil() &&
      symbol.value.id() != ID_code &&
      !is_static_constant_initializer(simplify_expr(symbol.value, *this)))
    {
      const exprt value = symbol.value;
      symbol_table.get_writeable_ref(symbol.name).value.make_nil();
      code_frontend_declt decl_statement{cpp_symbol_expr(symbol)};
      decl_statement.add_source_location() = symbol.location;
      new_code.add_to_operands(std::move(decl_statement));
      code_frontend_assignt assignment{cpp_symbol_expr(symbol), value};
      assignment.add_source_location() = symbol.location;
      new_code.add_to_operands(static_local_initialization(symbol, assignment));
      continue;
    }

    // Do we have an initializer that's not code?
    if(symbol.value.is_not_nil() && symbol.value.id() != ID_code)
    {
      decl_statement.copy_to_operands(symbol.value);
      // The value type should match the symbol type. For array types,
      // the size constant may have a different integer width (e.g.,
      // int vs long) while representing the same value, so we only
      // check the element type and size value in that case.
      DATA_INVARIANT(
        has_auto(symbol.type) || decl_statement.op1().type() == symbol.type ||
          (symbol.type.id() == ID_array &&
           decl_statement.op1().type().id() == ID_array),
        "declarator type should match symbol type");
    }

    new_code.add_to_operands(std::move(decl_statement));

    // is there a constructor to be called?
    if(symbol.value.is_not_nil())
    {
      DATA_INVARIANT(
        declarator.find(ID_init_args).is_nil(),
        "declarator should not have init_args");
      if(symbol.value.id() == ID_code)
      {
        new_code.copy_to_operands(
          symbol.is_static_lifetime
            ? static_local_initialization(symbol, to_code(symbol.value))
            : to_code(symbol.value));
        // N5008 [stmt.dcl]/3: a block-scope object with static storage
        // duration is initialized the first time control passes through
        // its declaration (static_local_initialization).  The symbol
        // itself keeps zero initialization ([basic.start.static]/2);
        // leaving the constructor CODE as its value made
        // __CPROVER_initialize assign a code block to the object (`static
        // const pair<...> __classnames[] = {...}' in libstdc++'s
        // regex_traits::lookup_classname; --validate-goto-model rejects the
        // assignment).
        if(symbol.is_static_lifetime)
          symbol_table.get_writeable_ref(symbol.name).value.make_nil();
      }
    }
    else
    {
      exprt object_expr = cpp_symbol_expr(symbol);

      already_typechecked_exprt::make_already_typechecked(object_expr);

      // For a default-initialized local/block-scope variable (no
      // initializer arguments), the selected default constructor must be
      // accessible at the point of declaration ([dcl.init],
      // [class.access]); cpp_constructor resolves it in the object's own
      // class scope, so check here from the enclosing scope.
      if(!declarator.init_args().has_operands())
        check_default_constructor_access(
          symbol.type, symbol.location, &cpp_scopes.current_scope());

      auto constructor_call = cpp_constructor(
        symbol.location,
        object_expr,
        paren_init_arguments(declarator.init_args().operands()),
        true);

      if(constructor_call.has_value())
      {
        new_code.add_to_operands(
          symbol.is_static_lifetime
            ? static_local_initialization(symbol, constructor_call.value())
            : std::move(constructor_call.value()));
      }
    }
  }

  code.swap(new_code);
}

/// N5008 [dcl.constexpr]/6, [expr.const]: a constexpr object of class type
/// is a constant; its members can be read in a constant expression (`constexpr
/// S s; static_assert(s.n() == 5)`).  Constant evaluation reads a const
/// object's symbol value, so that value must be the struct constant the
/// initialization produces -- for an object whose initialization is a
/// constructor call (`constexpr P p(42);`, the default constructor of
/// `constexpr S s;` applying default member initializers) or a
/// value-initialized temporary (`= S()`); a braced aggregate already yields
/// the constant.  The constant evaluator runs the constructor over the
/// zero-initialized object (as it does for a class-type template argument);
/// the recorded constant then also serves as the object's initializer.  When
/// evaluation fails the value stays as it was: the object is initialized at
/// run time as before, and a static_assert over it reports "could not be
/// evaluated".
void cpp_typecheckt::record_constexpr_object_value(
  const symbolt &symbol,
  const cpp_declaratort &declarator)
{
  if(symbol.is_type || symbol.type.id() != ID_struct_tag)
    return;

  const typet &object_type = symbol.type;

  exprt candidate;
  if(symbol.value.is_not_nil() && symbol.value.id() != ID_code)
  {
    if(symbol.value.id() == ID_struct)
      return; // already a constant
    candidate = symbol.value;
  }
  else if(symbol.value.id() == ID_code)
  {
    // the initialization is a constructor call on the object (`constexpr P
    // p = P();' copy-constructs from the temporary `P()'; `constexpr P
    // p(42);' at namespace scope) -- a function-call statement, or an
    // expression statement over a call side effect, possibly in a block:
    // construct a temporary the same way and evaluate that; for a copy or
    // move from a temporary of the same type, evaluate the temporary itself
    const codet *call_code = &to_code(symbol.value);
    if(
      call_code->get_statement() == ID_block &&
      call_code->operands().size() == 1)
      call_code = &to_code(call_code->op0());
    exprt::operandst ctor_arguments;
    exprt ctor_function;
    if(call_code->get_statement() == ID_function_call)
    {
      const code_function_callt &call = to_code_function_call(*call_code);
      ctor_function = call.function();
      ctor_arguments = call.arguments();
    }
    else if(
      call_code->get_statement() == ID_expression &&
      call_code->operands().size() == 1 &&
      call_code->op0().id() == ID_side_effect &&
      call_code->op0().get(ID_statement) == ID_function_call)
    {
      const auto &call = to_side_effect_expr_function_call(call_code->op0());
      ctor_function = call.function();
      ctor_arguments = call.arguments();
    }
    else
      return;
    if(
      ctor_function.id() != ID_symbol || ctor_arguments.empty() ||
      ctor_arguments.front().id() != ID_address_of)
      return;
    const symbolt *ctor =
      symbol_table.lookup(to_symbol_expr(ctor_function).get_identifier());
    if(
      ctor == nullptr || ctor->type.id() != ID_code ||
      to_code_type(ctor->type).return_type().id() != ID_constructor)
      return;
    if(
      ctor_arguments.size() == 2 && ctor_arguments[1].id() == ID_address_of &&
      to_address_of_expr(ctor_arguments[1]).object().id() == ID_side_effect &&
      to_address_of_expr(ctor_arguments[1]).object().get(ID_statement) ==
        ID_temporary_object &&
      to_address_of_expr(ctor_arguments[1]).object().type() == object_type)
    {
      candidate = to_address_of_expr(ctor_arguments[1]).object();
    }
    else
    {
      exprt::operandst operands(
        ctor_arguments.begin() + 1, ctor_arguments.end());
      for(auto &operand : operands)
        already_typechecked_exprt::make_already_typechecked(operand);
      try
      {
        sfinae_contextt sfinae_guard{*this};
        new_temporary(symbol.location, object_type, operands, candidate);
      }
      catch(...)
      {
        return;
      }
    }
  }
  else if(symbol.value.is_nil())
  {
    // the constructor call was emitted as code: evaluate the same
    // construction on a temporary
    try
    {
      sfinae_contextt sfinae_guard{*this};
      new_temporary(
        symbol.location,
        object_type,
        declarator.init_args().operands(),
        candidate);
    }
    catch(...)
    {
      return;
    }
  }
  else
    return;

  if(candidate.is_nil())
    return;

  const exprt folded = try_evaluate_constexpr(
    candidate,
    symbol_table,
    *this,
    [this](const irep_idt &callee) -> bool
    {
      const symbolt *csym = symbol_table.lookup(callee);
      if(csym == nullptr)
        return false;
      if(csym->value.type().id() == ID_code)
        return true; // already converted
      if(
        functions_being_typechecked.count(callee) != 0 ||
        deferred_typechecking.count(callee) != 0)
      {
        return false;
      }
      return convert_deferred_method_now(callee);
    });

  // the struct constant is both the object's value for constant expressions
  // (member reads and calls fold to it) and its static initializer
  if(folded.id() == ID_struct && folded.type() == object_type)
    symbol_table.get_writeable_ref(symbol.name).value = folded;
}

void cpp_typecheckt::typecheck_block(code_blockt &code)
{
  cpp_save_scopet saved_scope(cpp_scopes);
  cpp_scopet &scope = cpp_scopes.new_block_scope();
  if(next_block_scope_is_try)
  {
    try_block_scopes.insert(scope.prefix);
    next_block_scope_is_try = false;
  }

  c_typecheck_baset::typecheck_block(code);
}

bool cpp_typecheckt::msc_name_exists(const cpp_namet &name)
{
  // the lookup of a name ([basic.lookup]) as cpp_typecheck_resolvet::resolve
  // starts it; a qualifier that names nothing makes the name not exist, which
  // is no error
  cpp_save_scopet saved_scope{cpp_scopes};
  sfinae_contextt quiet{*this};
  try
  {
    cpp_typecheck_resolvet resolver{*this};
    irep_idt base_name;
    cpp_template_args_non_tct template_args;
    cpp_scopet &scope = resolver.resolve_scope(name, base_name, template_args);
    return !scope
              .lookup(
                base_name,
                name.is_qualified() ? cpp_scopet::QUALIFIED
                                    : cpp_scopet::RECURSIVE)
              .empty();
  }
  catch(...)
  {
    return false;
  }
}

/// Visual C++ (and clang++ -fms-extensions): the statements of
/// `__if_exists(name) { statements }' are compiled if name is declared at
/// this point, those of `__if_not_exists' if it is not, and the others are
/// not type-checked at all.  The braces do not make a block: the statements
/// are part of the enclosing block, so that their declarations are visible
/// after them; a decl_block keeps them in the current scope.
void cpp_typecheckt::typecheck_msc_if_exists(codet &code)
{
  PRECONDITION(code.operands().size() == 2);
  PRECONDITION(code.op1().id() == ID_code);

  const bool exists = msc_name_exists(to_cpp_name(code.op0()));
  if(exists != (code.get_statement() == ID_msc_if_exists))
  {
    code_skipt skip;
    skip.add_source_location() = code.source_location();
    code.swap(skip);
    return;
  }

  codet statements{ID_decl_block};
  statements.add_source_location() = code.source_location();
  for(auto &statement : code.op1().operands())
  {
    typecheck_code(to_code(statement));
    if(statement.is_not_nil())
      statements.add_to_operands(std::move(statement));
  }
  code.swap(statements);
}

/// Whether \p irep, not counting nested statements, has a braced initializer
/// list with a Visual C++ `__if_exists' or `__if_not_exists' group.
static bool has_msc_if_exists_initializer(const irept &irep)
{
  if(irep.id() == ID_initializer_list)
  {
    for(const auto &element : irep.get_sub())
    {
      if(
        element.id() == ID_msc_if_exists ||
        element.id() == ID_msc_if_not_exists)
      {
        return true;
      }
    }
  }

  for(const auto &sub : irep.get_sub())
  {
    if(sub.id() != ID_code && has_msc_if_exists_initializer(sub))
      return true;
  }

  for(const auto &named_sub : irep.get_named_sub())
  {
    if(
      !irept::is_comment(named_sub.first) && named_sub.second.id() != ID_code &&
      has_msc_if_exists_initializer(named_sub.second))
    {
      return true;
    }
  }

  return false;
}

void cpp_typecheckt::expand_msc_if_exists_initializers(irept &irep)
{
  // only visit (and so unshare) what has a group
  if(!has_msc_if_exists_initializer(irep))
    return;

  for(auto &sub : irep.get_sub())
  {
    if(sub.id() != ID_code)
      expand_msc_if_exists_initializers(sub);
  }

  for(auto &named_sub : irep.get_named_sub())
  {
    if(!irept::is_comment(named_sub.first) && named_sub.second.id() != ID_code)
      expand_msc_if_exists_initializers(named_sub.second);
  }

  if(irep.id() != ID_initializer_list)
    return;

  // Visual C++: `__if_exists(name) { initializer-list }' contributes its
  // elements to the enclosing braced initializer list if name is declared
  // here, `__if_not_exists' if it is not (the parser's
  // rInitializeExpr made the group)
  irept::subt elements;
  for(auto &element : irep.get_sub())
  {
    if(element.id() != ID_msc_if_exists && element.id() != ID_msc_if_not_exists)
    {
      elements.push_back(std::move(element));
      continue;
    }

    exprt &group = static_cast<exprt &>(element);
    DATA_INVARIANT(
      group.operands().size() == 2 &&
        group.operands()[1].id() == ID_initializer_list,
      "an __if_exists group has a name and a list of elements");
    if(
      msc_name_exists(to_cpp_name(group.operands()[0])) ==
      (group.id() == ID_msc_if_exists))
    {
      for(auto &grouped : group.operands()[1].operands())
        elements.push_back(std::move(grouped));
    }
  }
  irep.get_sub().swap(elements);
}
