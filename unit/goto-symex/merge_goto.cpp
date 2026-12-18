/*******************************************************************\

Module: Unit tests for goto_symext::merge_goto

Author: Kiro

\*******************************************************************/

#include <util/c_types.h>
#include <util/magic.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/options.h>
#include <util/pointer_expr.h>
#include <util/ssa_expr.h>
#include <util/symbol_table.h>

#include <analyses/dirty.h>
#include <goto-symex/goto_symex.h>
#include <goto-symex/path_storage.h>
#include <goto-symex/symex_target_equation.h>
#include <testing-utils/use_catch.h>

namespace
{
/// goto_symext with merge_goto accessible
class merge_goto_symext : public goto_symext
{
public:
  using goto_symext::goto_symext;
  using goto_symext::merge_goto;
};

void add_to_symbol_table(
  symbol_tablet &symbol_table,
  const symbol_exprt &symbol_expr)
{
  symbolt symbol{symbol_expr.identifier(), symbol_expr.type(), irep_idt{}};
  symbol.value = symbol_expr;
  symbol.is_thread_local = true;
  symbol_table.insert(symbol);
}
} // namespace

SCENARIO(
  "merge_goto merges value sets before the phi assignments",
  "[core][goto-symex][merge_goto]")
{
  symbol_tablet symbol_table;
  const signedbv_typet int_type{32};
  const symbol_exprt a{"a", int_type};
  const symbol_exprt b{"b", int_type};
  const symbol_exprt c{"c", bool_typet{}};
  const symbol_exprt p{"p", pointer_type(int_type)};
  add_to_symbol_table(symbol_table, a);
  add_to_symbol_table(symbol_table, b);
  add_to_symbol_table(symbol_table, c);
  add_to_symbol_table(symbol_table, p);
  namespacet ns{symbol_table};

  null_message_handlert message_handler;
  symex_target_equationt equation{message_handler};
  optionst options;
  path_fifot path_storage;
  guard_managert guard_manager;
  merge_goto_symext symex{
    message_handler,
    symbol_table,
    equation,
    options,
    path_storage,
    guard_manager};

  goto_programt program;
  program.add(goto_programt::make_skip());
  symex_targett::sourcet source{"fun", program.instructions.begin()};
  std::size_t fresh_name_count = 1;
  auto fresh_name = [&fresh_name_count](const irep_idt &)
  { return fresh_name_count++; };
  goto_symex_statet state{
    source,
    DEFAULT_MAX_FIELD_SENSITIVITY_ARRAY_SIZE,
    true,
    irep_idt{},
    guard_manager,
    fresh_name};
  incremental_dirtyt dirty;
  goto_functiont function;
  dirty.populate_dirty_for_function("fun", function);
  state.dirty = &dirty;

  GIVEN("A pointer that only one of two paths assigns, to one of two objects")
  {
    // the path that does not assign p (p is at generation 0 there)
    goto_statet unassigned{state};
    const exprt c_l2 = state.rename<L2>(c, ns).get();
    (void)state.assignment(
      ssa_exprt{p},
      if_exprt{c_l2, address_of_exprt{a}, address_of_exprt{b}},
      ns,
      true,
      true);
    goto_statet assigned{state};
    static_cast<goto_statet &>(state) = std::move(unassigned);

    WHEN("The path that assigns it is merged into the one that does not")
    {
      symex.merge_goto(source, std::move(assigned), state);

      THEN("The pointer's value set has the two objects only")
      {
        const ssa_exprt p_l1 = state.rename_ssa<L1>(ssa_exprt{p}, ns).get();
        const std::vector<exprt> values =
          state.value_set.get_value_set(p_l1, ns);
        REQUIRE(values.size() == 2);
        for(const exprt &value : values)
        {
          REQUIRE(value.id() == ID_object_descriptor);
          const exprt &root = to_object_descriptor_expr(value).root_object();
          const irep_idt object = is_ssa_expr(root)
                                    ? to_ssa_expr(root).get_object_name()
                                    : to_symbol_expr(root).get_identifier();
          REQUIRE((object == "a" || object == "b"));
        }
      }
    }
  }
}
