/*******************************************************************\

Module: Interpreter unit tests.

Author: Diffblue Ltd.

\*******************************************************************/

#include <goto-programs/interpreter_class.h>

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/message.h>
#include <util/mp_arith.h>
#include <util/pointer_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <goto-programs/goto_functions.h>

#include <testing-utils/use_catch.h>

#include <climits>

typedef interpretert::mp_vectort mp_vectort;

class interpreter_testt
{
  symbol_tablet symbol_table;
  goto_functionst goto_functions;
  null_message_handlert null_message_handler;
  interpretert interpreter;

public:
  explicit interpreter_testt()
    : interpreter(symbol_table, goto_functions, null_message_handler)
  {
  }

  mp_vectort evaluate(const exprt &expression)
  {
    return interpreter.evaluate(expression);
  }

  void add_symbol(const symbolt &symbol)
  {
    symbol_table.add(symbol);
  }
};

SCENARIO("interpreter evaluation null pointer expressions")
{
  interpreter_testt interpreter_test;
  mp_vectort null_vector = {0};

  THEN("null pointer without operands")
  {
    unsignedbv_typet java_char(16);
    pointer_typet pointer_type(java_char, sizeof(void *) * CHAR_BIT);

    null_pointer_exprt constant_expr{pointer_type};

    mp_vectort mp_vector = interpreter_test.evaluate(constant_expr);

    REQUIRE_THAT(mp_vector, Catch::Equals(null_vector));
  }
  THEN("null pointer with operands")
  {
    pointer_typet outer_pointer_type(empty_typet(), sizeof(void *) * CHAR_BIT);
    constant_exprt outer_expression(
      "0000000000000000000000000000000000000000000000000000000000000000",
      outer_pointer_type);

    outer_expression.add_to_operands(null_pointer_exprt(
      pointer_typet(empty_typet(), sizeof(void *) * CHAR_BIT)));

    mp_vectort mp_vector = interpreter_test.evaluate(outer_expression);

    REQUIRE_THAT(mp_vector, Catch::Equals(null_vector));
  }
}

SCENARIO(
  "interpreter evaluation of shifts and rotations",
  "[core][goto-programs][interpreter]")
{
  interpreter_testt interpreter_test;

  // the value of op (of type type) shifted or rotated by distance bits
  const auto evaluate = [&interpreter_test](
                          const irep_idt &id,
                          const mp_integer &op,
                          const typet &type,
                          std::size_t distance)
  {
    const shift_exprt expr{
      from_integer(op, type), id, from_integer(distance, unsignedbv_typet{8})};
    return interpreter_test.evaluate(expr);
  };

  const signedbv_typet s8{8}, s32{32}, s64{64};
  const unsignedbv_typet u8{8}, u64{64};

  THEN("the result has the representation of a signed result type")
  {
    REQUIRE(evaluate(ID_shl, -1, s64, 1) == mp_vectort{-2});
    REQUIRE(evaluate(ID_shl, -1, s32, 1) == mp_vectort{-2});
    REQUIRE(evaluate(ID_lshr, -4, s8, 0) == mp_vectort{-4});
    REQUIRE(evaluate(ID_lshr, -4, s8, 1) == mp_vectort{126});
    REQUIRE(evaluate(ID_ashr, -5, s64, 0) == mp_vectort{-5});
    REQUIRE(evaluate(ID_ror, 1, s8, 1) == mp_vectort{-128});
    REQUIRE(evaluate(ID_rol, 0x40, s8, 1) == mp_vectort{-128});
  }

  THEN("the result has the representation of an unsigned result type")
  {
    REQUIRE(evaluate(ID_shl, 1, u64, 63) == mp_vectort{power(2, 63)});
    REQUIRE(evaluate(ID_lshr, 0xfc, u8, 1) == mp_vectort{0x7e});
    REQUIRE(evaluate(ID_ashr, 0x80, u8, 1) == mp_vectort{0xc0});
    REQUIRE(evaluate(ID_ror, 0xcf, u8, 5) == mp_vectort{0x7e});
    REQUIRE(evaluate(ID_rol, 0xcf, u8, 5) == mp_vectort{0xf9});
  }

  THEN("a negative distance is read as an unsigned bit pattern")
  {
    // the value of op (of type type) shifted or rotated by -1 as an s8
    const auto by_minus_one =
      [&interpreter_test,
       &s8](const irep_idt &id, const mp_integer &op, const typet &type)
    {
      const shift_exprt expr{from_integer(op, type), id, from_integer(-1, s8)};
      return interpreter_test.evaluate(expr);
    };

    REQUIRE(by_minus_one(ID_shl, 1, s32) == mp_vectort{0});
    REQUIRE(by_minus_one(ID_lshr, 0x80, u8) == mp_vectort{0});
    REQUIRE(by_minus_one(ID_ashr, -8, s32) == mp_vectort{-1});
    // the distance 255 is 7 modulo 8
    REQUIRE(by_minus_one(ID_rol, 0x81, u8) == mp_vectort{0xc0});
    REQUIRE(by_minus_one(ID_ror, 0x81, u8) == mp_vectort{0x03});
  }
}

SCENARIO(
  "interpreter evaluation of bit-vector operations",
  "[core][goto-programs][interpreter]")
{
  interpreter_testt interpreter_test;

  const auto evaluate = [&interpreter_test](const exprt &expr)
  { return interpreter_test.evaluate(expr); };

  const signedbv_typet s8{8}, s32{32};
  const unsignedbv_typet u8{8}, u32{32}, u64{64}, u128{128};
  const mp_integer s32_min = -power(2, 31), s32_max = power(2, 31) - 1;
  const mp_integer u32_max = power(2, 32) - 1;

  THEN("results of arithmetic operations wrap around")
  {
    const auto u32_max_expr = from_integer(u32_max, u32);
    const auto s32_min_expr = from_integer(s32_min, s32);

    REQUIRE(
      evaluate(plus_exprt{u32_max_expr, from_integer(1, u32)}) ==
      mp_vectort{0});
    REQUIRE(
      evaluate(plus_exprt{from_integer(s32_max, s32), from_integer(1, s32)}) ==
      mp_vectort{s32_min});
    REQUIRE(
      evaluate(plus_exprt{from_integer(100, s8), from_integer(100, s8)}) ==
      mp_vectort{-56});
    REQUIRE(
      evaluate(plus_exprt{
        from_integer(power(2, 128) - 1, u128), from_integer(1, u128)}) ==
      mp_vectort{0});
    REQUIRE(
      evaluate(minus_exprt{from_integer(0, u32), from_integer(1, u32)}) ==
      mp_vectort{u32_max});
    REQUIRE(
      evaluate(minus_exprt{s32_min_expr, from_integer(1, s32)}) ==
      mp_vectort{s32_max});
    REQUIRE(
      evaluate(
        mult_exprt{from_integer(0x10000, u32), from_integer(0x10000, u32)}) ==
      mp_vectort{0});
    REQUIRE(
      evaluate(
        mult_exprt{from_integer(0x10000, s32), from_integer(0x8000, s32)}) ==
      mp_vectort{s32_min});
    REQUIRE(
      evaluate(mult_exprt{
        from_integer(power(2, 64) - 1, u64), from_integer(2, u64)}) ==
      mp_vectort{power(2, 64) - 2});
    REQUIRE(
      evaluate(unary_minus_exprt{from_integer(1, u32)}) == mp_vectort{u32_max});
    REQUIRE(evaluate(unary_minus_exprt{s32_min_expr}) == mp_vectort{s32_min});
    REQUIRE(
      evaluate(div_exprt{s32_min_expr, from_integer(-1, s32)}) ==
      mp_vectort{s32_min});
    REQUIRE(
      evaluate(div_exprt{from_integer(-7, s32), from_integer(2, s32)}) ==
      mp_vectort{-3});
  }

  THEN("the remainder has the sign of the dividend")
  {
    REQUIRE(
      evaluate(mod_exprt{from_integer(-7, s32), from_integer(2, s32)}) ==
      mp_vectort{-1});
    REQUIRE(
      evaluate(mod_exprt{from_integer(7, s32), from_integer(-2, s32)}) ==
      mp_vectort{1});
    REQUIRE(
      evaluate(mod_exprt{from_integer(s32_min, s32), from_integer(-1, s32)}) ==
      mp_vectort{0});
    REQUIRE(
      evaluate(
        mod_exprt{from_integer(u32_max - 6, u32), from_integer(4, u32)}) ==
      mp_vectort{1});
  }

  THEN("bitwise operations accept operands of any sign")
  {
    const auto minus_one = from_integer(-1, s32);

    REQUIRE(
      evaluate(bitand_exprt{from_integer(5, u32), from_integer(3, u32)}) ==
      mp_vectort{1});
    REQUIRE(
      evaluate(bitand_exprt{minus_one, from_integer(5, s32)}) == mp_vectort{5});
    REQUIRE(
      evaluate(bitand_exprt{from_integer(-128, s8), from_integer(-1, s8)}) ==
      mp_vectort{-128});
    REQUIRE(
      evaluate(multi_ary_exprt{
        ID_bitand,
        {minus_one, from_integer(-2, s32), from_integer(7, s32)},
        s32}) == mp_vectort{6});
    REQUIRE(
      evaluate(bitor_exprt{from_integer(-8, s32), from_integer(1, s32)}) ==
      mp_vectort{-7});
    REQUIRE(
      evaluate(bitxor_exprt{minus_one, from_integer(1, s32)}) ==
      mp_vectort{-2});
    REQUIRE(evaluate(bitnot_exprt{from_integer(0, s32)}) == mp_vectort{-1});
    REQUIRE(evaluate(bitnot_exprt{minus_one}) == mp_vectort{0});
    REQUIRE(evaluate(bitnot_exprt{from_integer(0, u8)}) == mp_vectort{255});
    REQUIRE(
      evaluate(bitand_exprt{true_exprt{}, false_exprt{}}) == mp_vectort{0});
    REQUIRE(
      evaluate(bitor_exprt{true_exprt{}, false_exprt{}}) == mp_vectort{1});
  }

  THEN("bitwise operations read operands as patterns of the result width")
  {
    // the type of these expressions is the type of their first operand
    REQUIRE(
      evaluate(bitand_exprt{from_integer(-1, s8), from_integer(0x0f, u8)}) ==
      mp_vectort{0x0f});
    REQUIRE(
      evaluate(bitor_exprt{from_integer(0, u8), from_integer(-1, s32)}) ==
      mp_vectort{0xff});
  }

  THEN("conversions yield the representation of the target type")
  {
    const auto cast = [&evaluate](const mp_integer &value, const typet &type)
    {
      return evaluate(
        typecast_exprt{from_integer(value, signedbv_typet{32}), type});
    };

    REQUIRE(cast(300, u8) == mp_vectort{44});
    REQUIRE(cast(200, s8) == mp_vectort{-56});
    REQUIRE(cast(-1, u64) == mp_vectort{power(2, 64) - 1});
    REQUIRE(cast(-1, bv_typet{8}) == mp_vectort{255});
    REQUIRE(cast(256, c_bool_typet{8}) == mp_vectort{1});
    REQUIRE(cast(9, c_bit_field_typet{u32, 3}) == mp_vectort{1});
    REQUIRE(cast(4, c_bit_field_typet{s32, 3}) == mp_vectort{-4});
    REQUIRE(cast(300, c_enum_typet{s8}) == mp_vectort{44});
    REQUIRE(cast(-1, c_enum_typet{u8}) == mp_vectort{255});

    type_symbolt enum_symbol{"tag-E", c_enum_typet{s8}, ID_C};
    interpreter_test.add_symbol(enum_symbol);
    REQUIRE(cast(200, c_enum_tag_typet{"tag-E"}) == mp_vectort{-56});
  }
}
