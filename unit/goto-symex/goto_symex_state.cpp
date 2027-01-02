/*******************************************************************\

Module: Unit tests for goto_symex_statet

Author: Diffblue Ltd.

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/magic.h>
#include <util/namespace.h>
#include <util/pointer_offset_size.h>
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

SCENARIO(
  "Goto symex state renaming of array sizes without simplification",
  "[core][goto-symex][goto-symex-state][rename]")
{
  // Initialize goto state, with simplification disabled as by --no-simplify
  std::list<goto_programt::instructiont> target;
  symex_targett::sourcet source{"fun", target.begin()};
  guard_managert manager;
  std::size_t fresh_name_count = 1;
  auto fresh_name = [&fresh_name_count](const irep_idt &)
  { return fresh_name_count++; };
  goto_symex_statet state{
    source,
    DEFAULT_MAX_FIELD_SENSITIVITY_ARRAY_SIZE,
    false,
    irep_idt{},
    manager,
    fresh_name};

  // Initialize dirty field of state
  incremental_dirtyt dirty;
  goto_functiont function;
  dirty.populate_dirty_for_function("fun", function);
  state.dirty = &dirty;

  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  const unsignedbv_typet size_type{64};
  const unsignedbv_typet char_type{8};
  const symbol_exprt n{"n", size_type};
  add_to_symbol_table(symbol_table, n);
  const ssa_exprt ssa_n{n};

  GIVEN("A size `n` assigned a constant expression that is not a constant")
  {
    // Without simplification, constant propagation records values such as
    // `(size_t)(signed long)(size_t)4` for the size of a variable-length
    // array, as for the buffer in the model of memcpy.
    const typecast_exprt rhs{
      typecast_exprt{from_integer(4, size_type), signedbv_typet{64}},
      size_type};
    REQUIRE_FALSE(rhs.is_constant());
    const auto l2_n = state.assignment(ssa_n, rhs, ns, false, true, false);
    REQUIRE(l2_n.get().identifier() == "n!0#1");

    WHEN("The type `char[n]` is renamed to L2")
    {
      typet type = array_typet{char_type, n};
      state.rename(type, irep_idt{}, ns);

      THEN("The size is the constant 4")
      {
        const exprt &size = to_array_type(type).size();
        REQUIRE(size.is_constant());
        REQUIRE(numeric_cast_v<mp_integer>(to_constant_expr(size)) == 4);
        const auto bits = pointer_offset_bits(type, ns);
        REQUIRE(bits.has_value());
        REQUIRE(*bits == bitst{32});
      }
    }

    WHEN("The type `struct { char member[n]; }` is renamed to L2")
    {
      typet type = struct_typet{{{"member", array_typet{char_type, n}}}};
      state.rename(type, irep_idt{}, ns);

      THEN("The size of the member is the constant 4")
      {
        const exprt &size =
          to_array_type(to_struct_type(type).components().front().type())
            .size();
        REQUIRE(size.is_constant());
        REQUIRE(numeric_cast_v<mp_integer>(to_constant_expr(size)) == 4);
      }
    }

    WHEN("The type of `a` with type `char[n]` is renamed to L2")
    {
      const symbol_exprt a{"a", array_typet{char_type, n}};
      add_to_symbol_table(symbol_table, a);
      const exprt l2_a = state.rename(a, ns).get();

      THEN("The size is the constant 4")
      {
        const exprt &size = to_array_type(l2_a.type()).size();
        REQUIRE(size.is_constant());
        REQUIRE(numeric_cast_v<mp_integer>(to_constant_expr(size)) == 4);
      }
    }
  }

  GIVEN("A size `n` that is not constant-propagated")
  {
    WHEN("The type `char[n + 0]` is renamed to L2")
    {
      typet type =
        array_typet{char_type, plus_exprt{n, from_integer(0, size_type)}};
      state.rename(type, irep_idt{}, ns);

      THEN("The size is renamed, but not simplified")
      {
        const exprt &size = to_array_type(type).size();
        REQUIRE(size.id() == ID_plus);
        REQUIRE(to_ssa_expr(to_plus_expr(size).op0()).identifier() == "n!0#0");
      }
    }
  }
}
