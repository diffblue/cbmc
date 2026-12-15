/*******************************************************************\

Module: Unit test for util/arith_tools.h

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>

#include <testing-utils/use_catch.h>

TEST_CASE("is_power_of_two", "[unit][util][arith_tools]")
{
  REQUIRE(!is_power_of_two(0));
  REQUIRE(is_power_of_two(1));
  REQUIRE(is_power_of_two(2));
  REQUIRE(!is_power_of_two(3));
  REQUIRE(is_power_of_two(4));
}

TEST_CASE("bvrep2integer of width 0", "[unit][util][arith_tools]")
{
  // a zero-width bit-field's type has the single value 0
  const irep_idt zero = integer2bvrep(0, 0);
  REQUIRE(bvrep2integer(zero, 0, true) == 0);
  REQUIRE(bvrep2integer(zero, 0, false) == 0);
  REQUIRE(bvrep2integer(integer2bvrep(-1, 0), 0, true) == 0);
}
