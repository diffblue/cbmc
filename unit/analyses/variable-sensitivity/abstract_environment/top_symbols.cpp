/*******************************************************************\

 Module: Tests for abstract_environmentt with symbols that are top

 Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Tests that abstract_environmentt treats a symbol that its map does not
/// contain as top, e.g., after havoc.

#include <util/arith_tools.h>
#include <util/bitvector_types.h>

#include <goto-programs/goto_program.h>

#include <analyses/variable-sensitivity/abstract_environment.h>
#include <analyses/variable-sensitivity/constant_abstract_value.h>
#include <analyses/variable-sensitivity/variable_sensitivity_object_factory.h>
#include <analyses/variable-sensitivity/variable_sensitivity_test_helpers.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

#include <algorithm>

SCENARIO(
  "abstract_environment: symbols that are top in one environment",
  "[core][analyses][variable-sensitivity][abstract_environment]")
{
  auto config = vsd_configt::constant_domain();
  config.context_tracking.data_dependency_context = false;
  config.context_tracking.last_write_context = false;
  auto object_factory =
    variable_sensitivity_object_factoryt::configured_with(config);
  const namespacet &ns = empty_namespace;

  const signedbv_typet type{32};
  const symbol_exprt x{"x", type};
  const symbol_exprt y{"y", type};

  abstract_environmentt start{object_factory};
  start.make_top();
  const auto value2 = make_constant(from_integer(2, type), start, ns);
  const auto value3 = make_constant(from_integer(3, type), start, ns);
  start.assign(x, value2, ns);
  start.assign(y, value3, ns);

  GIVEN("an environment that was made top and then assigned y again")
  {
    abstract_environmentt end{start};
    end.havoc("test");
    end.assign(y, value3, ns);
    REQUIRE(end.eval(x, ns)->is_top());

    THEN("x, which is top only in that environment, is a modified symbol")
    {
      const auto modified = abstract_environmentt::modified_symbols(start, end);
      REQUIRE(
        std::find(modified.begin(), modified.end(), x.identifier()) !=
        modified.end());
    }
  }

  GIVEN("an environment that does not contain x, which is therefore top")
  {
    abstract_environmentt other{object_factory};
    other.make_top();
    other.assign(y, value3, ns);
    REQUIRE(other.eval(x, ns)->is_top());

    goto_programt program;
    const goto_programt::const_targett location =
      program.add(goto_programt::make_skip());

    WHEN("it is merged into one in which x is 2")
    {
      abstract_environmentt merged{start};
      const bool modified = merged.merge(other, location, widen_modet::no);

      THEN("x is top in the result, and y is unchanged")
      {
        REQUIRE(modified);
        REQUIRE(merged.eval(x, ns)->is_top());
        REQUIRE(merged.eval(y, ns)->to_constant() == from_integer(3, type));
      }
    }

    WHEN("one in which x is 2 is merged into it")
    {
      abstract_environmentt merged{other};
      const bool modified = merged.merge(start, location, widen_modet::no);

      THEN("x stays top")
      {
        REQUIRE(!modified);
        REQUIRE(merged.eval(x, ns)->is_top());
      }
    }
  }
}
