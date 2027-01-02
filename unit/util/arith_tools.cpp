/*******************************************************************\

Module: Unit test for util/arith_tools.h

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>

#include <testing-utils/use_catch.h>

TEST_CASE("address_bits", "[unit][util][arith_tools]")
{
  // at least one bit, also for zero or one values
  REQUIRE(address_bits(0) == 1);
  REQUIRE(address_bits(1) == 1);
  REQUIRE(address_bits(2) == 1);
  REQUIRE(address_bits(3) == 2);
  REQUIRE(address_bits(4) == 2);
  REQUIRE(address_bits(5) == 3);
  REQUIRE(address_bits(8) == 3);
  REQUIRE(address_bits(9) == 4);
  REQUIRE(address_bits(power(2, 64)) == 64);
  REQUIRE(address_bits(power(2, 64) + 1) == 65);
}

TEST_CASE("bits_to_represent", "[unit][util][arith_tools]")
{
  REQUIRE(bits_to_represent(0) == 1);
  REQUIRE(bits_to_represent(1) == 1);
  REQUIRE(bits_to_represent(2) == 2);
  REQUIRE(bits_to_represent(3) == 2);
  // unlike address_bits, powers of two need one more bit
  REQUIRE(bits_to_represent(4) == 3);
  REQUIRE(bits_to_represent(7) == 3);
  REQUIRE(bits_to_represent(8) == 4);
  REQUIRE(bits_to_represent(power(2, 64) - 1) == 64);
  REQUIRE(bits_to_represent(power(2, 64)) == 65);

  // the least width that holds n
  for(mp_integer n = 0; n <= 1025; ++n)
  {
    const std::size_t width = bits_to_represent(n);
    REQUIRE(n < power(2, width));
    REQUIRE((width == 1 || n >= power(2, width - 1)));
  }
}

TEST_CASE("is_power_of_two", "[unit][util][arith_tools]")
{
  REQUIRE(!is_power_of_two(0));
  REQUIRE(is_power_of_two(1));
  REQUIRE(is_power_of_two(2));
  REQUIRE(!is_power_of_two(3));
  REQUIRE(is_power_of_two(4));
}
