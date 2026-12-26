/*******************************************************************\

Module: Unit tests for constant_setst

Author: Kiro

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/magic.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/symbol_table.h>

#include <analyses/dirty.h>
#include <goto-symex/goto_symex_state.h>
#include <goto-symex/simplify_expr_with_value_set.h>
#include <testing-utils/use_catch.h>

#include <set>

static void add_to_symbol_table(
  symbol_tablet &symbol_table,
  const symbol_exprt &symbol_expr)
{
  symbolt symbol{symbol_expr.identifier(), symbol_expr.type(), irep_idt{}};
  symbol.value = symbol_expr;
  symbol.is_thread_local = true;
  symbol_table.insert(symbol);
}

SCENARIO("Sets of constants of L2 names", "[core][goto-symex][constant-sets]")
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
  const signedbv_typet int_type{32};
  const symbol_exprt c{"c", bool_typet{}};
  const symbol_exprt x{"x", int_type};
  const symbol_exprt y{"y", int_type};
  const symbol_exprt z{"z", int_type};
  const symbol_exprt p{"p", pointer_type(int_type)};
  for(const auto &s : {c, x, y, z, p})
    add_to_symbol_table(symbol_table, s);
  const exprt l2_c = state.rename(c, ns).get();
  const exprt one = from_integer(1, int_type);
  const exprt two = from_integer(2, int_type);
  const exprt three = from_integer(3, int_type);

  // the value of x is 1 or 2
  const ssa_exprt l2_x =
    state.assignment(ssa_exprt{x}, if_exprt{l2_c, one, two}, ns, true, true)
      .get();
  const auto evaluate = [&](const exprt &e)
  { return state.constant_sets.evaluate(e, ns); };
  const auto constants_of = [&](const ssa_exprt &l2)
  {
    std::set<mp_integer> result;
    const auto constants = state.constant_sets.constants(l2.get_identifier());
    REQUIRE(constants.has_value());
    for(const auto &c : *constants)
      result.insert(numeric_cast_v<mp_integer>(to_constant_expr(c)));
    return result;
  };

  GIVEN("x assigned `c ? 1 : 2`")
  {
    THEN("x has the set {1, 2}")
    {
      REQUIRE(constants_of(l2_x) == std::set<mp_integer>{1, 2});
    }
    THEN("comparisons that all of the set's constants decide are decided")
    {
      REQUIRE(evaluate(equal_exprt{l2_x, three}) == false_exprt{});
      REQUIRE(evaluate(notequal_exprt{three, l2_x}) == true_exprt{});
      REQUIRE(
        evaluate(binary_relation_exprt{l2_x, ID_lt, three}) == true_exprt{});
      REQUIRE(
        evaluate(binary_relation_exprt{
          plus_exprt{l2_x, three}, ID_ge, three}) == true_exprt{});
      REQUIRE(
        evaluate(equal_exprt{
          typecast_exprt{l2_x, unsignedbv_typet{8}},
          from_integer(0, unsignedbv_typet{8})}) == false_exprt{});
    }
    THEN("Boolean combinations of comparisons are decided")
    {
      REQUIRE(
        evaluate(or_exprt{equal_exprt{l2_x, one}, equal_exprt{l2_x, two}}) ==
        true_exprt{});
      REQUIRE(
        evaluate(and_exprt{
          notequal_exprt{l2_x, one}, equal_exprt{l2_x, one}}) == false_exprt{});
    }
    THEN("comparisons that the constants give different results stay open")
    {
      REQUIRE_FALSE(evaluate(equal_exprt{l2_x, one}).has_value());
      REQUIRE_FALSE(
        evaluate(binary_relation_exprt{l2_x, ID_lt, two}).has_value());
    }
    THEN("comparisons with another symbol stay open")
    {
      const exprt l2_y = state.rename(y, ns).get();
      REQUIRE_FALSE(
        evaluate(equal_exprt{plus_exprt{l2_x, l2_y}, three}).has_value());
    }
    THEN("the simplifier with the sets decides the comparison")
    {
      exprt e = equal_exprt{l2_x, three};
      simplify_expr_with_value_sett{
        state.value_set, irep_idt{}, ns, &state.constant_sets}
        .simplify(e);
      REQUIRE(e == false_exprt{});
      exprt without = equal_exprt{l2_x, three};
      simplify_expr_with_value_sett{state.value_set, irep_idt{}, ns}.simplify(
        without);
      REQUIRE(without == equal_exprt{l2_x, three});
      exprt disjunction =
        or_exprt{equal_exprt{l2_x, one}, equal_exprt{l2_x, two}};
      simplify_expr_with_value_sett{
        state.value_set, irep_idt{}, ns, &state.constant_sets}
        .simplify(disjunction);
      REQUIRE(disjunction == true_exprt{});
    }
    THEN("a condition that one constant of the set satisfies gives it")
    {
      const auto only =
        state.constant_sets.only_value(notequal_exprt{l2_x, one}, ns);
      REQUIRE(only.has_value());
      REQUIRE(only->first == l2_x);
      REQUIRE(only->second == two);
      REQUIRE_FALSE(state.constant_sets
                      .only_value(binary_relation_exprt{l2_x, ID_lt, three}, ns)
                      .has_value());
    }
    THEN("applying such a condition propagates the constant")
    {
      goto_statet branch{state};
      branch.apply_condition(notequal_exprt{l2_x, one}, state, ns);
      const auto propagated =
        branch.propagation.find(to_ssa_expr(l2_x).get_l1_object_identifier());
      REQUIRE(propagated.has_value());
      REQUIRE(propagated->get() == two);
    }
  }

  GIVEN("Copies and merges of x")
  {
    THEN("a copy of x has the set of x")
    {
      const ssa_exprt l2_y =
        state.assignment(ssa_exprt{y}, l2_x, ns, true, true).get();
      REQUIRE(constants_of(l2_y) == std::set<mp_integer>{1, 2});
    }
    THEN("a merge of x and 3 has the set {1, 2, 3}")
    {
      const ssa_exprt l2_y =
        state
          .assignment(ssa_exprt{y}, if_exprt{l2_c, three, l2_x}, ns, true, true)
          .get();
      REQUIRE(constants_of(l2_y) == std::set<mp_integer>{1, 2, 3});
    }
    THEN("a merge of x and a name without a set has no set")
    {
      const exprt l2_z = state.rename(z, ns).get();
      const ssa_exprt l2_y =
        state
          .assignment(ssa_exprt{y}, if_exprt{l2_c, l2_z, l2_x}, ns, true, true)
          .get();
      REQUIRE_FALSE(
        state.constant_sets.constants(l2_y.get_identifier()).has_value());
    }
    THEN("other expressions of x have no set")
    {
      const ssa_exprt l2_y =
        state.assignment(ssa_exprt{y}, plus_exprt{l2_x, one}, ns, true, true)
          .get();
      REQUIRE_FALSE(
        state.constant_sets.constants(l2_y.get_identifier()).has_value());
    }
    THEN("an assignment that does not record values gives no set")
    {
      const ssa_exprt l2_y =
        state.assignment(ssa_exprt{y}, l2_x, ns, true, false).get();
      REQUIRE_FALSE(
        state.constant_sets.constants(l2_y.get_identifier()).has_value());
    }
  }

  GIVEN("x merged with many constants")
  {
    // y is one of 0, ..., 99, merged one at a time
    exprt previous = from_integer(100, int_type);
    ssa_exprt l2_y{y};
    for(int i = 0; i < 100; ++i)
    {
      l2_y = state
               .assignment(
                 ssa_exprt{y},
                 if_exprt{l2_c, from_integer(i, int_type), previous},
                 ns,
                 true,
                 true)
               .get();
      previous = l2_y;
    }
    THEN("the set has all of them")
    {
      REQUIRE(constants_of(l2_y).size() == 101);
    }
    THEN("comparisons are decided by the least and greatest constant")
    {
      REQUIRE(
        evaluate(binary_relation_exprt{
          l2_y, ID_le, from_integer(100, int_type)}) == true_exprt{});
      REQUIRE(
        evaluate(binary_relation_exprt{
          l2_y, ID_lt, from_integer(0, int_type)}) == false_exprt{});
      REQUIRE(
        evaluate(equal_exprt{l2_y, from_integer(101, int_type)}) ==
        false_exprt{});
      REQUIRE_FALSE(
        evaluate(equal_exprt{l2_y, from_integer(50, int_type)}).has_value());
      REQUIRE_FALSE(
        evaluate(binary_relation_exprt{l2_y, ID_lt, from_integer(50, int_type)})
          .has_value());
    }
    THEN("a condition that one constant satisfies gives it")
    {
      const auto only = state.constant_sets.only_value(
        binary_relation_exprt{l2_y, ID_ge, from_integer(100, int_type)}, ns);
      REQUIRE(only.has_value());
      REQUIRE(only->second == from_integer(100, int_type));
    }
  }

  GIVEN("x merged with 10, so that x is 1, 2 or 10")
  {
    const ssa_exprt l2_y = state
                             .assignment(
                               ssa_exprt{y},
                               if_exprt{l2_c, from_integer(10, int_type), l2_x},
                               ns,
                               true,
                               true)
                             .get();
    const exprt between = and_exprt{
      binary_relation_exprt{l2_y, ID_gt, three},
      binary_relation_exprt{l2_y, ID_lt, from_integer(7, int_type)}};
    THEN("a range between the constants without one of them is decided")
    {
      REQUIRE(evaluate(between) == false_exprt{});
      REQUIRE(evaluate(not_exprt{between}) == true_exprt{});
    }
    THEN("so is the constant that satisfies a condition")
    {
      const auto only = state.constant_sets.only_value(
        or_exprt{between, binary_relation_exprt{l2_y, ID_gt, three}}, ns);
      REQUIRE(only.has_value());
      REQUIRE(only->second == from_integer(10, int_type));
    }
  }

  GIVEN("A pointer assigned one of two addresses")
  {
    const symbol_exprt a{"a", int_type};
    const symbol_exprt b{"b", int_type};
    add_to_symbol_table(symbol_table, a);
    add_to_symbol_table(symbol_table, b);
    const ssa_exprt l2_p =
      state
        .assignment(
          ssa_exprt{p},
          if_exprt{l2_c, address_of_exprt{a}, address_of_exprt{b}},
          ns,
          true,
          true)
        .get();
    THEN("it has no set (value sets track pointers)")
    {
      REQUIRE_FALSE(
        state.constant_sets.constants(l2_p.get_identifier()).has_value());
    }
  }
}
