/*******************************************************************\

Module: Unit tests for remove_vector

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for remove_vector

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <goto-programs/goto_functions.h>
#include <goto-programs/remove_vector.h>

#include <testing-utils/invariant.h>
#include <testing-utils/use_catch.h>

#include <vector>

TEST_CASE(
  "remove_vector: typecasts from vectors",
  "[core][goto-programs][remove_vector]")
{
  // the byte order of byte extracts, and the index type
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_x86_64();

  const unsignedbv_typet index_type{64};
  const unsignedbv_typet u8{8};
  const constant_exprt eight = from_integer(8, index_type);
  const vector_typet v8qu{index_type, u8, eight};
  const vector_typet v2su{
    index_type, unsignedbv_typet{32}, from_integer(2, index_type)};
  const symbol_exprt v{"v", v8qu};

  symbol_tablet symbol_table;
  goto_functionst goto_functions;
  goto_programt &body = goto_functions.function_map["f"].body;

  SECTION("to an integer of the same size: a bit cast")
  {
    // goto-cc used to produce such typecasts for `(unsigned long long)v`
    const unsignedbv_typet u64{64};
    body.add(goto_programt::make_assignment(
      symbol_exprt{"x", u64}, typecast_exprt{v, u64}));

    remove_vector(symbol_table, goto_functions);

    const exprt &rhs = body.instructions.front().assign_rhs();
    REQUIRE(rhs.id() == ID_byte_extract_little_endian);
    const byte_extract_exprt &byte_extract = to_byte_extract_expr(rhs);
    REQUIRE(byte_extract.type() == u64);
    REQUIRE(byte_extract.offset() == 0);
    REQUIRE(byte_extract.op() == symbol_exprt{"v", array_typet{u8, eight}});
  }

  SECTION("to a vector: unchanged, apart from the vector types")
  {
    const symbol_exprt w{"w", v2su};
    body.add(goto_programt::make_assignment(w, typecast_exprt{v, v2su}));

    remove_vector(symbol_table, goto_functions);

    const exprt &rhs = body.instructions.front().assign_rhs();
    REQUIRE(rhs.id() == ID_typecast);
    REQUIRE(rhs.type().id() == ID_array);
    REQUIRE(to_typecast_expr(rhs).op().type() == array_typet{u8, eight});
  }

  SECTION("to any other scalar: no meaning")
  {
    const cbmc_invariants_should_throwt invariants_throw;
    const std::vector<typet> targets{unsignedbv_typet{32}, double_type()};
    for(const typet &target : targets)
    {
      goto_functionst other_functions;
      other_functions.function_map["f"].body.add(goto_programt::make_assignment(
        symbol_exprt{"y", target}, typecast_exprt{v, target}));

      REQUIRE_THROWS_MATCHES(
        remove_vector(symbol_table, other_functions),
        invariant_failedt,
        invariant_failure_containing(
          "a typecast from a vector to a scalar has an integer type of the "
          "same size"));
    }
  }
}
