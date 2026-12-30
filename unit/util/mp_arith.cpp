/*******************************************************************\

Module: Unit test for the shifts and rotations in util/mp_arith.h

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/invariant.h>
#include <util/mp_arith.h>

#include <testing-utils/use_catch.h>

#include <string>
#include <vector>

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

TEST_CASE(
  "mp_arith shifts by distances beyond 64 bits",
  "[core][util][mp_arith]")
{
  const mp_integer two_to_100 = power(2, 100);

  REQUIRE(arith_left_shift(0xcf, two_to_100, 8) == 0);
  REQUIRE(logic_left_shift(0xcf, two_to_100, 8) == 0);
  REQUIRE(logic_right_shift(0xcf, two_to_100, 8) == 0);
  REQUIRE(arith_right_shift(0xcf, two_to_100, 8) == -1);
  REQUIRE(arith_right_shift(0x4f, two_to_100, 8) == 0);
  REQUIRE(rotate_left(0xcf, two_to_100 + 5, 8) == 0xf9);
  REQUIRE(rotate_right(0xcf, two_to_100 + 5, 8) == 0x7e);
}

TEST_CASE("mp_arith operands wider than the pattern", "[core][util][mp_arith]")
{
  // all of these are the 8-bit pattern 11001111 modulo 2^8
  const mp_integer two_to_100 = power(2, 100);
  for(const mp_integer &a :
      {mp_integer(0x1cf),
       mp_integer(-305),
       two_to_100 + 0xcf,
       -two_to_100 - 49})
  {
    REQUIRE(arith_left_shift(a, 5, 8) == 0xe0);
    REQUIRE(logic_left_shift(a, 5, 8) == -32);
    REQUIRE(arith_right_shift(a, 5, 8) == -2);
    REQUIRE(logic_right_shift(a, 5, 8) == 6);
    REQUIRE(rotate_right(a, 5, 8) == 0x7e);
    REQUIRE(rotate_left(a, 5, 8) == 0xf9);
  }
}

TEST_CASE(
  "mp_arith shifts by distance 0 and of 1-bit patterns",
  "[core][util][mp_arith]")
{
  // distance 0 yields the pattern, as unsigned or two's complement number
  for(const mp_integer &a : {mp_integer(0xcf), mp_integer(-49)})
  {
    REQUIRE(arith_left_shift(a, 0, 8) == 0xcf);
    REQUIRE(logic_left_shift(a, 0, 8) == -49);
    REQUIRE(arith_right_shift(a, 0, 8) == -49);
    REQUIRE(logic_right_shift(a, 0, 8) == 0xcf);
    REQUIRE(rotate_right(a, 0, 8) == 0xcf);
    REQUIRE(rotate_left(a, 0, 8) == 0xcf);
  }

  // the 1-bit pattern 1 is 1 as unsigned and -1 as two's complement number
  REQUIRE(arith_left_shift(1, 0, 1) == 1);
  REQUIRE(logic_left_shift(1, 0, 1) == -1);
  REQUIRE(arith_right_shift(1, 0, 1) == -1);
  REQUIRE(logic_right_shift(1, 0, 1) == 1);
  REQUIRE(arith_left_shift(1, 1, 1) == 0);
  REQUIRE(logic_left_shift(1, 1, 1) == 0);
  REQUIRE(arith_right_shift(1, 1, 1) == -1);
  REQUIRE(arith_right_shift(-2, 1, 1) == 0);
  REQUIRE(logic_right_shift(1, 1, 1) == 0);
  REQUIRE(rotate_right(1, 1, 1) == 1);
  REQUIRE(rotate_left(-1, 3, 1) == 1);
}

TEST_CASE("mp_arith shifts of 64-bit patterns", "[core][util][mp_arith]")
{
  const mp_integer two_to_64 = power(2, 64);

  // these computed 1LL << 64 or shifted a 64-bit number by 64 before
  REQUIRE(arith_right_shift(-5, 0, 64) == -5);
  REQUIRE(rotate_right(1, 0, 64) == 1);
  REQUIRE(rotate_left(1, 0, 64) == 1);
  REQUIRE(arith_left_shift(1, 64, 64) == 0);
  REQUIRE(logic_left_shift(1, 64, 64) == 0);
  REQUIRE(logic_right_shift(1, 64, 64) == 0);
  REQUIRE(arith_right_shift(1, 64, 64) == 0);
  REQUIRE(arith_right_shift(-1, 64, 64) == -1);

  REQUIRE(rotate_left(power(2, 63), 1, 64) == 1);
  REQUIRE(rotate_right(1, 1, 64) == power(2, 63));
  REQUIRE(arith_left_shift(-1, 1, 64) == two_to_64 - 2);
  REQUIRE(logic_left_shift(-1, 1, 64) == -2);
  REQUIRE(logic_right_shift(-1, 1, 64) == power(2, 63) - 1);
}

enum class shiftt
{
  SHL,
  LSHR,
  ASHR,
  ROL,
  ROR
};

/// Reference for the shifts and rotations in util/mp_arith.h, computed on
/// the string of '0' and '1' (most significant bit first) that integer2binary
/// gives for the \p width-bit pattern of \p a.
/// \param shift: the operation
/// \param a: the operand
/// \param b: the distance
/// \param width: the width of the pattern
/// \return the resulting \p width-bit pattern as a string of '0' and '1'
static std::string reference(
  shiftt shift,
  const mp_integer &a,
  const mp_integer &b,
  std::size_t width)
{
  const std::string bits = integer2binary(a, width);
  if(width == 0)
    return bits;

  // shifts by the width or more vacate every bit
  const std::size_t d = b >= width ? width : numeric_cast_v<std::size_t>(b);
  const std::size_t r = numeric_cast_v<std::size_t>(b % width);

  switch(shift)
  {
  case shiftt::SHL:
    return bits.substr(d) + std::string(d, '0');
  case shiftt::LSHR:
    return std::string(d, '0') + bits.substr(0, width - d);
  case shiftt::ASHR:
    return std::string(d, bits[0]) + bits.substr(0, width - d);
  case shiftt::ROL:
    return bits.substr(r) + bits.substr(0, r);
  case shiftt::ROR:
    return bits.substr(width - r) + bits.substr(0, width - r);
  }

  UNREACHABLE;
}

TEST_CASE(
  "mp_arith shifts agree with a bit-string reference",
  "[core][util][mp_arith]")
{
  const std::size_t widths[] = {
    0, 1, 2, 3, 7, 8, 9, 31, 32, 33, 63, 64, 65, 127, 128, 129};

  for(const std::size_t width : widths)
  {
    const mp_integer two_to_width = power(2, width);
    std::vector<mp_integer> operands = {
      0,
      1,
      -1,
      0xcf,
      -49,
      two_to_width - 1,
      two_to_width + 5,
      -two_to_width - 5,
      power(2, width + 70) + 3,
      string2integer("5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a", 16)};
    if(width != 0)
    {
      operands.push_back(two_to_width / 2);
      operands.push_back(two_to_width / 2 - 1);
      operands.push_back(-two_to_width / 2);
    }

    std::vector<mp_integer> distances = {power(2, 64), power(2, 100) + 3};
    for(std::size_t d = 0; d <= width + 2; ++d)
      distances.push_back(d);

    for(const mp_integer &a : operands)
    {
      for(const mp_integer &b : distances)
      {
        INFO("width " << width << ", a = " << a << ", b = " << b);

        const std::string shl = reference(shiftt::SHL, a, b, width);
        REQUIRE(arith_left_shift(a, b, width) == binary2integer(shl, false));
        REQUIRE(logic_left_shift(a, b, width) == binary2integer(shl, true));
        REQUIRE(
          logic_right_shift(a, b, width) ==
          binary2integer(reference(shiftt::LSHR, a, b, width), false));
        REQUIRE(
          arith_right_shift(a, b, width) ==
          binary2integer(reference(shiftt::ASHR, a, b, width), true));
        REQUIRE(
          rotate_left(a, b, width) ==
          binary2integer(reference(shiftt::ROL, a, b, width), false));
        REQUIRE(
          rotate_right(a, b, width) ==
          binary2integer(reference(shiftt::ROR, a, b, width), false));
      }
    }
  }
}
