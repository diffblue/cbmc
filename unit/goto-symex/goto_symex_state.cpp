/*******************************************************************\

Module: Unit tests for goto_symex_statet

Author: Diffblue Ltd.

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/magic.h>
#include <util/namespace.h>
#include <util/symbol_table.h>

#include <analyses/dirty.h>
#include <goto-symex/goto_symex_state.h>
#include <testing-utils/use_catch.h>

static void add_to_symbol_table(
  symbol_tablet &symbol_table,
  const symbol_exprt &symbol_expr)
{
  symbolt symbol{symbol_expr.identifier(), symbol_expr.type(), irep_idt{}};
  symbol.value = symbol_expr;
  symbol.is_thread_local = true;
  symbol_table.insert(symbol);
}

SCENARIO(
  "Renaming a field of an object whose type has a variable array size",
  "[core][goto-symex][goto-symex-state][rename]")
{
  std::list<goto_programt::instructiont> target;
  symex_targett::sourcet source{"fun", target.begin()};
  guard_managert manager;
  std::size_t fresh_name_count = 1;
  auto fresh_name = [&fresh_name_count](const irep_idt &)
  { return fresh_name_count++; };
  goto_symex_statet state{
    source,
    DEFAULT_MAX_FIELD_SENSITIVITY_ARRAY_SIZE,
    true,
    irep_idt{},
    manager,
    fresh_name};
  incremental_dirtyt dirty;
  goto_functiont function;
  dirty.populate_dirty_for_function("fun", function);
  state.dirty = &dirty;

  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  const symbol_exprt n{"n", size_type()};
  add_to_symbol_table(symbol_table, n);
  const array_typet array_type{char_type(), n};
  const constant_exprt two = from_integer(2, size_type());

  // n = 2, so renaming `n` to L2 yields the constant 2
  (void)state.assignment(ssa_exprt{n}, two, ns, true, true, false);

  GIVEN("Two SSA expressions for element 0 of an array `a` of type char[n]")
  {
    const symbol_exprt a{"a", array_type};
    add_to_symbol_table(symbol_table, a);
    const index_exprt a0{a, from_integer(0, c_index_type())};
    // one built from `a`, as in the program, whose type contains `n`
    const ssa_exprt from_program{a0};
    // one built from `a` renamed to L1, as field sensitivity does, whose type
    // contains `n!0`
    const ssa_exprt l1_a = state.rename_ssa<L1>(ssa_exprt{a}, ns).get();
    REQUIRE(to_array_type(l1_a.type()).size() != n);
    ssa_exprt from_l1 = l1_a;
    from_l1.set_expression(
      index_exprt{l1_a.get_original_expr(), from_integer(0, c_index_type())});
    REQUIRE(from_program.get_original_expr() != from_l1.get_original_expr());

    WHEN("Both are renamed to L2")
    {
      const exprt l2_from_program = state.rename(from_program, ns).get();
      const exprt l2_from_l1 = state.rename(from_l1, ns).get();

      THEN("The results are equal, as their identifiers are")
      {
        REQUIRE(is_ssa_expr(l2_from_program));
        REQUIRE(
          to_ssa_expr(l2_from_program).identifier() ==
          to_ssa_expr(l2_from_l1).identifier());
        REQUIRE(l2_from_program == l2_from_l1);
      }
      THEN("The array in the original expression has the renamed type")
      {
        const exprt &original = to_ssa_expr(l2_from_l1).get_original_expr();
        REQUIRE(
          to_array_type(to_index_expr(original).array().type()).size() == two);
      }
    }
  }

  GIVEN("An L1 SSA expression for the member `f` of type char[n] of `s`")
  {
    const struct_typet struct_type{{{"f", array_type}}};
    const symbol_exprt s{"s", struct_type};
    add_to_symbol_table(symbol_table, s);
    // as field sensitivity builds it from `s` renamed to L1
    const ssa_exprt l1_s = state.rename_ssa<L1>(ssa_exprt{s}, ns).get();
    ssa_exprt l1_s_f = l1_s;
    l1_s_f.set_expression(member_exprt{
      l1_s.get_original_expr(),
      to_struct_type(l1_s.type()).components().front()});

    WHEN("It is renamed to L2")
    {
      const exprt l2_s_f = state.rename(l1_s_f, ns).get();

      THEN("Its type and that of member `f` of `s` are char[2]")
      {
        REQUIRE(is_ssa_expr(l2_s_f));
        REQUIRE(to_array_type(l2_s_f.type()).size() == two);
        const member_exprt &original =
          to_member_expr(to_ssa_expr(l2_s_f).get_original_expr());
        REQUIRE(original.type() == l2_s_f.type());
        REQUIRE(
          to_struct_type(original.compound().type())
            .get_component("f")
            .type() == l2_s_f.type());
      }
    }
  }
}

SCENARIO(
  "Goto symex state assignment",
  "[core][goto-symex][goto-symex-state][assignment]")
{
  // Initialize goto state
  std::list<goto_programt::instructiont> target;
  symex_targett::sourcet source{"fun", target.begin()};
  guard_managert manager;
  std::size_t fresh_name_count = 1;
  auto fresh_name = [&fresh_name_count](const irep_idt &) {
    return fresh_name_count++;
  };
  goto_symex_statet state{
    source,
    DEFAULT_MAX_FIELD_SENSITIVITY_ARRAY_SIZE,
    true,
    irep_idt{},
    manager,
    fresh_name};

  // Initialize dirty field of state
  incremental_dirtyt dirty;
  goto_functiont function;
  dirty.populate_dirty_for_function("fun", function);
  state.dirty = &dirty;

  GIVEN("An L1 lhs and an L2 rhs of type int")
  {
    // Initialize symbol table with an integer symbol `foo`
    symbol_tablet symbol_table;
    namespacet ns{symbol_table};
    const signedbv_typet int_type{32};
    const symbol_exprt foo{"foo", int_type};
    add_to_symbol_table(symbol_table, foo);
    const ssa_exprt ssa_foo{foo};

    WHEN("Symbol `foo` is assigned constant integer `475`")
    {
      const exprt rhs1 = from_integer(475, int_type);
      const auto result =
        state.assignment(ssa_foo, rhs1, ns, true, true, false);
      THEN("The result is `foo` renamed to L2")
      {
        REQUIRE(result.get().identifier() == "foo!0#1");
      }
      THEN("The propagation map contains an entry for `foo`")
      {
        const auto l1_foo = state.rename_ssa<L1>(ssa_foo, ns);
        const auto foo_propagated =
          state.propagation.find(l1_foo.get().identifier());
        REQUIRE(foo_propagated.has_value());
        const auto foo_value =
          numeric_cast_v<mp_integer>(to_constant_expr(foo_propagated->get()));
        REQUIRE(foo_value == 475);
      }
      THEN("The target equations are unchanged")
      {
        REQUIRE(state.symex_target == nullptr);
      }
      THEN("Symbol `foo` is assigned another integer 1834")
      {
        const exprt rhs2 = from_integer(1834, int_type);
        const auto result2 =
          state.assignment(ssa_foo, rhs2, ns, true, true, false);

        THEN("The level 2 index of `foo` is incremented")
        {
          REQUIRE(result2.get().identifier() == "foo!0#2");
        }
        THEN("The propagation map entry for `foo` is updated")
        {
          const auto l1_foo = state.rename_ssa<L1>(ssa_foo, ns);
          const auto foo_propagated =
            state.propagation.find(l1_foo.get().identifier());
          REQUIRE(foo_propagated.has_value());
          const auto foo_value =
            numeric_cast_v<mp_integer>(to_constant_expr(foo_propagated->get()));
          REQUIRE(foo_value == 1834);
        }
        THEN("The target equations are unchanged")
        {
          REQUIRE(state.symex_target == nullptr);
        }
      }
    }
  }

  GIVEN("An L1 lhs and an L2 rhs of pointer type")
  {
    // Initialize symbol table with a pointer symbol `foo`
    symbol_tablet symbol_table;
    namespacet ns{symbol_table};
    const signedbv_typet int_type{32};
    const pointer_typet int_pointer_type = pointer_type(int_type);
    const symbol_exprt foo{"foo", int_pointer_type};
    add_to_symbol_table(symbol_table, foo);
    const ssa_exprt ssa_foo{foo};

    WHEN("Symbol `foo` is assigned a null pointer")
    {
      const null_pointer_exprt null_pointer{int_pointer_type};
      const auto result =
        state.assignment(ssa_foo, null_pointer, ns, true, true, false);
      THEN("The result is `foo` renamed to L2")
      {
        REQUIRE(result.get().identifier() == "foo!0#1");
      }
      THEN("The value set contains an entry for `foo`")
      {
        const auto l1_foo = state.rename_ssa<L1>(ssa_foo, ns);
        const std::vector<exprt> value_set =
          state.value_set.get_value_set(l1_foo.get(), ns);
        REQUIRE(value_set.size() == 1);
        const auto object_descriptor =
          expr_try_dynamic_cast<object_descriptor_exprt>(value_set[0]);
        REQUIRE(object_descriptor != nullptr);
        REQUIRE(object_descriptor->object().id() == ID_null_object);
      }
      THEN("The target equations are unchanged")
      {
        REQUIRE(state.symex_target == nullptr);
      }
      THEN("Symbol `foo` is assigned `&int_value`")
      {
        const symbol_exprt int_value{"int_value", int_type};
        add_to_symbol_table(symbol_table, int_value);
        const address_of_exprt rhs2{int_value};
        const renamedt<exprt, L2> l2_rhs2 = state.rename(rhs2, ns);
        const auto result2 =
          state.assignment(ssa_foo, l2_rhs2.get(), ns, true, true, false);

        THEN("The level 2 index of `foo` is incremented")
        {
          REQUIRE(result2.get().identifier() == "foo!0#2");
        }
        THEN("The value set for `foo` is updated to contain int_value!0")
        {
          const auto l1_foo = state.rename_ssa<L1>(ssa_foo, ns);
          const std::vector<exprt> value_set =
            state.value_set.get_value_set(l1_foo.get(), ns);
          REQUIRE(value_set.size() == 1);
          const auto object_descriptor =
            expr_try_dynamic_cast<object_descriptor_exprt>(value_set[0]);
          REQUIRE(object_descriptor != nullptr);
          const symbol_exprt object_symbol =
            to_symbol_expr(object_descriptor->object());
          REQUIRE(object_symbol.identifier() == "int_value!0");
          REQUIRE(object_descriptor->offset() == 0);
        }
        THEN("The target equations are unchanged")
        {
          REQUIRE(state.symex_target == nullptr);
        }
      }
    }
  }
}
