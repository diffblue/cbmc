/*******************************************************************\

Module: Interpreter unit tests.

Author: Diffblue Ltd.

\*******************************************************************/

#include <goto-programs/interpreter_class.h>

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/message.h>
#include <util/mp_arith.h>
#include <util/pointer_expr.h>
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
}
