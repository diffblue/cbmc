/*******************************************************************\

Module: Unit test for the shifts and rotations in util/mp_arith.h

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/mp_arith.h>

#include <testing-utils/use_catch.h>

TEST_CASE("mp_arith shifts of narrow patterns", "[core][util][mp_arith]")
{
  // 8-bit pattern 11001111, given as unsigned and as signed value
  for(const mp_integer &a : {mp_integer(0xcf), mp_integer(-49)})
  {
    REQUIRE(arith_left_shift(a, 5, 8) == 0xe0);
    REQUIRE(logic_left_shift(a, 5, 8) == -32);
    REQUIRE(arith_right_shift(a, 5, 8) == -2);
    REQUIRE(logic_right_shift(a, 5, 8) == 6);
    REQUIRE(rotate_right(a, 5, 8) == 0x7e);
    REQUIRE(rotate_left(a, 5, 8) == 0xf9);
  }

  // shifting by the width or more
  REQUIRE(arith_left_shift(0xcf, 8, 8) == 0);
  REQUIRE(logic_left_shift(0xcf, 9, 8) == 0);
  REQUIRE(arith_right_shift(0xcf, 8, 8) == -1);
  REQUIRE(arith_right_shift(0x4f, 100, 8) == 0);
  REQUIRE(logic_right_shift(0xcf, 8, 8) == 0);

  // rotating by the width is the identity, and the distance is taken
  // modulo the width
  REQUIRE(rotate_right(0xcf, 0, 8) == 0xcf);
  REQUIRE(rotate_left(0xcf, 8, 8) == 0xcf);
  REQUIRE(rotate_right(0xcf, 13, 8) == 0x7e);
  REQUIRE(rotate_left(1, 0, 2) == 1);
}

TEST_CASE("mp_arith shifts of wide patterns", "[core][util][mp_arith]")
{
  const mp_integer two_to_100 = power(2, 100);

  REQUIRE(arith_left_shift(1, 100, 128) == two_to_100);
  REQUIRE(arith_left_shift(1, 127, 128) == power(2, 127));
  REQUIRE(logic_left_shift(1, 127, 128) == -power(2, 127));
  REQUIRE(arith_left_shift(3, 127, 128) == power(2, 127));
  REQUIRE(logic_right_shift(two_to_100, 99, 128) == 2);
  REQUIRE(logic_right_shift(-1, 64, 128) == power(2, 64) - 1);
  REQUIRE(arith_right_shift(-two_to_100, 98, 128) == -4);
  REQUIRE(arith_right_shift(power(2, 127), 126, 128) == -2);
  REQUIRE(rotate_left(1, 127, 128) == power(2, 127));
  REQUIRE(rotate_right(1, 1, 128) == power(2, 127));
  REQUIRE(rotate_left(power(2, 127) + 1, 1, 128) == 3);

  // 64 bits: the result is no longer limited by long long
  REQUIRE(arith_left_shift(1, 63, 64) == power(2, 63));
  REQUIRE(logic_left_shift(1, 63, 64) == -power(2, 63));
  REQUIRE(logic_right_shift(-1, 0, 64) == power(2, 64) - 1);
}

TEST_CASE("mp_arith shifts of zero-width patterns", "[core][util][mp_arith]")
{
  // the only 0-bit pattern is 0, whatever the operand and the distance
  for(const mp_integer &a : {mp_integer(0), mp_integer(1), mp_integer(-1)})
  {
    for(const mp_integer &b : {mp_integer(0), mp_integer(3), power(2, 100)})
    {
      REQUIRE(arith_left_shift(a, b, 0) == 0);
      REQUIRE(logic_left_shift(a, b, 0) == 0);
      REQUIRE(arith_right_shift(a, b, 0) == 0);
      REQUIRE(logic_right_shift(a, b, 0) == 0);
      REQUIRE(rotate_right(a, b, 0) == 0);
      REQUIRE(rotate_left(a, b, 0) == 0);
    }
  }
}
