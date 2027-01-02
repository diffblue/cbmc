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

  /// Allocate memory for \p symbol and store \p value in it.
  void store(const symbol_exprt &symbol, const mp_integer &value)
  {
    // reserve address 0, which stands for NULL
    if(interpreter.memory.size() == 0)
      interpreter.build_memory_map();
    interpreter.assign(interpreter.build_memory_map(symbol), {value});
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
  "interpreter evaluation of shifts by distances of other types",
  "[core][goto-programs][interpreter]")
{
  interpreter_testt interpreter_test;
  const unsignedbv_typet u8{8};
  const exprt x = from_integer(0xb5, u8);

  THEN("a shift by a bit-field distance is evaluated")
  {
    const symbol_exprt d{"d", c_bit_field_typet{u8, 3}};
    interpreter_test.store(d, 2);
    REQUIRE(interpreter_test.evaluate(shl_exprt{x, d}) == mp_vectort{0xd4});
  }

  THEN(
    "a shift by a distance of type bv, which has no numeric interpretation, "
    "is not evaluated")
  {
    const symbol_exprt d{"d", bv_typet{8}};
    interpreter_test.store(d, 2);
    REQUIRE(interpreter_test.evaluate(d) == mp_vectort{2});
    for(const irep_idt &id : {ID_shl, ID_lshr, ID_ashr, ID_rol, ID_ror})
      REQUIRE(interpreter_test.evaluate(shift_exprt{x, id, d}).empty());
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
