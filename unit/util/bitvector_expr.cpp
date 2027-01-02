// Author: Diffblue Ltd.

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/cout_message.h>
#include <util/exception_utils.h>
#include <util/ieee_float.h>
#include <util/mathematical_types.h>
#include <util/std_expr.h>
#include <util/validate_expressions.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

TEST_CASE(
  "Overflow expression construction as binary_overflow_exprt",
  "[core][util][expr]")
{
  std::string kind;
  std::function<bool(const exprt &)> can_cast;
  using rowt = std::pair<std::string, std::function<bool(const exprt &)>>;
  std::tie(kind, can_cast) = GENERATE(
    rowt{"+", can_cast_expr<plus_overflow_exprt>},
    rowt{"*", can_cast_expr<mult_overflow_exprt>},
    rowt{"-", can_cast_expr<minus_overflow_exprt>},
    rowt{"shl", can_cast_expr<shl_overflow_exprt>});
  SECTION("For " + kind + " overflow.")
  {
    const symbol_exprt left{"left", unsignedbv_typet{8}};
    const symbol_exprt right{"right", unsignedbv_typet{8}};
    const binary_overflow_exprt overflow{left, kind, right};
    SECTION("Expression can be downcast.")
    {
      REQUIRE(can_cast(overflow));
    }
    SECTION("Operand getters")
    {
      REQUIRE(overflow.lhs() == left);
      REQUIRE(overflow.rhs() == right);
    }
  }
}

TEMPLATE_TEST_CASE(
  "Overflow expression sub classes",
  "[core][util][expr]",
  plus_overflow_exprt,
  mult_overflow_exprt,
  minus_overflow_exprt,
  shl_overflow_exprt)
{
  SECTION("Construction")
  {
    const symbol_exprt left{"left", unsignedbv_typet{8}};
    const symbol_exprt right{"right", unsignedbv_typet{8}};
    const TestType sub_class{left, right};
    SECTION("Upcast")
    {
      const auto binary_overflow_expr =
        expr_try_dynamic_cast<binary_overflow_exprt>(sub_class);
      REQUIRE(binary_overflow_expr);
      SECTION("Downcast")
      {
        REQUIRE(expr_try_dynamic_cast<TestType>(*binary_overflow_expr));
      }
    }
    SECTION("Operand getters")
    {
      REQUIRE(sub_class.lhs() == left);
      REQUIRE(sub_class.rhs() == right);
    }
  }
}

TEST_CASE("onehot expression lowering", "[core][util][expr]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);
  satcheckt satcheck{message_handler};
  boolbvt boolbv{empty_namespace, satcheck, message_handler};
  unsignedbv_typet u8{8};

  GIVEN("A bit-vector that is one-hot")
  {
    boolbv << onehot_exprt{from_integer(64, u8)}.lower();

    THEN("the lowering of onehot is true")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }
  }

  GIVEN("A bit-vector that is not one-hot")
  {
    boolbv << onehot_exprt{from_integer(5, u8)}.lower();

    THEN("the lowering of onehot is false")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }

  GIVEN("A bit-vector that is not one-hot")
  {
    boolbv << onehot_exprt{from_integer(0, u8)}.lower();

    THEN("the lowering of onehot is false")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }

  GIVEN("A bit-vector that is one-hot")
  {
    boolbv << onehot0_exprt{from_integer(64, u8)}.lower();

    THEN("the lowering of onehot0 is true")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }
  }

  GIVEN("A bit-vector that is zero")
  {
    boolbv << onehot0_exprt{from_integer(0, u8)}.lower();

    THEN("the lowering of onehot0 is true")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }
  }

  GIVEN("A bit-vector with two bits set")
  {
    boolbv << onehot0_exprt{from_integer(5, u8)}.lower();

    THEN("the lowering of onehot0 is false")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }

  GIVEN("A bit-vector with all bits but one set")
  {
    boolbv << onehot0_exprt{from_integer(0xfe, u8)}.lower();

    THEN("the lowering of onehot0 is false")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }
}

TEST_CASE("reduction and replication expression lowering", "[core][util][expr]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  // We prove full equivalence between an expression and its lowering by
  // constraining a symbolic operand `x` such that the original expression
  // and its lowering disagree, and then checking that this is unsatisfiable.
  // boolbv handles the reduction/replication operators natively, so this
  // compares the native encoding against the lowered form for every possible
  // value of `x`.

  GIVEN("A symbolic bit-vector operand and reduction_xor")
  {
    satcheckt satcheck{message_handler};
    boolbvt boolbv{empty_namespace, satcheck, message_handler};
    const symbol_exprt x{"x", unsignedbv_typet{8}};
    const reduction_xor_exprt red{x};

    // original != lowering is true exactly when they disagree
    boolbv << notequal_exprt{red, red.lower()};

    THEN("the lowering of reduction_xor is equivalent to the original")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }

  GIVEN("A symbolic bit-vector operand and reduction_xnor")
  {
    satcheckt satcheck{message_handler};
    boolbvt boolbv{empty_namespace, satcheck, message_handler};
    const symbol_exprt x{"x", unsignedbv_typet{8}};
    const reduction_xnor_exprt red{x};

    boolbv << notequal_exprt{red, red.lower()};

    THEN("the lowering of reduction_xnor is equivalent to the original")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }

  GIVEN("A symbolic bit-vector operand and replication")
  {
    satcheckt satcheck{message_handler};
    boolbvt boolbv{empty_namespace, satcheck, message_handler};
    const unsignedbv_typet u4{4};
    const symbol_exprt x{"x", u4};
    const std::size_t times = 3;
    const replication_exprt repl{
      from_integer(times, integer_typet{}), x, unsignedbv_typet{4 * times}};

    // original != lowering is true exactly when they disagree
    boolbv << notequal_exprt{repl, repl.lower()};

    THEN("the lowering of replication is equivalent to the original")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }

  GIVEN("A symbolic bit-vector operand and a single replication")
  {
    satcheckt satcheck{message_handler};
    boolbvt boolbv{empty_namespace, satcheck, message_handler};
    const unsignedbv_typet u8{8};
    const symbol_exprt x{"x", u8};
    const replication_exprt repl{from_integer(1, integer_typet{}), x, u8};

    boolbv << notequal_exprt{repl, repl.lower()};

    THEN("the lowering of a single replication is equivalent to the original")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }
}

TEMPLATE_TEST_CASE(
  "reduction expression sub classes",
  "[core][util][expr]",
  reduction_and_exprt,
  reduction_or_exprt,
  reduction_nand_exprt,
  reduction_nor_exprt,
  reduction_xor_exprt,
  reduction_xnor_exprt)
{
  const symbol_exprt sym{"x", unsignedbv_typet{4}};
  const TestType red{sym};

  SECTION("can_cast_expr true for matching expression")
  {
    REQUIRE(can_cast_expr<TestType>(red));
  }

  SECTION("can_cast_expr false for non-matching expression")
  {
    const plus_exprt binary{sym, sym};
    REQUIRE_FALSE(can_cast_expr<TestType>(binary));
  }

  SECTION("expr_try_dynamic_cast round-trip")
  {
    const exprt &base = red;
    auto *p = expr_try_dynamic_cast<TestType>(base);
    REQUIRE(p != nullptr);
    REQUIRE(p->op() == sym);
  }
}

TEST_CASE("is_shift_distance_type", "[core][util][expr]")
{
  const unsignedbv_typet u32{32};
  const signedbv_typet s32{32};

  SECTION("types with a numeric interpretation")
  {
    REQUIRE(is_shift_distance_type(unsignedbv_typet{8}));
    REQUIRE(is_shift_distance_type(signedbv_typet{8}));
    REQUIRE(is_shift_distance_type(c_bool_typet{8}));
    REQUIRE(is_shift_distance_type(integer_typet{}));
    REQUIRE(is_shift_distance_type(natural_typet{}));
    REQUIRE(is_shift_distance_type(c_enum_typet{u32}));
    REQUIRE(is_shift_distance_type(c_bit_field_typet{u32, 3}));
    REQUIRE(is_shift_distance_type(c_bit_field_typet{s32, 3}));
    REQUIRE(is_shift_distance_type(c_bit_field_typet{c_bool_typet{8}, 1}));
  }

  SECTION("types without a numeric interpretation")
  {
    REQUIRE_FALSE(is_shift_distance_type(bv_typet{8}));
    REQUIRE_FALSE(is_shift_distance_type(bool_typet{}));
    REQUIRE_FALSE(
      is_shift_distance_type(ieee_float_spect::single_precision().to_type()));
    REQUIRE_FALSE(is_shift_distance_type(c_enum_typet{bv_typet{8}}));
    REQUIRE_FALSE(is_shift_distance_type(c_bit_field_typet{bv_typet{8}, 3}));
    REQUIRE_FALSE(
      is_shift_distance_type(c_bit_field_typet{c_enum_typet{u32}, 3}));
  }
}

TEST_CASE("Well-formedness of shift distances", "[core][util][expr]")
{
  const unsignedbv_typet u8{8};
  const symbol_exprt x{"x", u8};
  const auto is_well_formed = [](const exprt &expr)
  {
    try
    {
      check_expr(expr, validation_modet::EXCEPTION);
      return true;
    }
    catch(const incorrect_goto_program_exceptiont &)
    {
      return false;
    }
  };

  for(const irep_idt &id : {ID_shl, ID_lshr, ID_ashr, ID_rol, ID_ror})
  {
    SECTION(id2string(id))
    {
      REQUIRE(is_well_formed(shift_exprt{x, id, symbol_exprt{"d", u8}}));
      REQUIRE(is_well_formed(
        shift_exprt{x, id, symbol_exprt{"d", c_bit_field_typet{u8, 3}}}));
      REQUIRE(is_well_formed(shift_exprt{x, id, 3}));
      REQUIRE_FALSE(
        is_well_formed(shift_exprt{x, id, symbol_exprt{"d", bv_typet{8}}}));
      REQUIRE_FALSE(is_well_formed(
        shift_exprt{x, id, constant_exprt{integer2bvrep(3, 8), bv_typet{8}}}));
    }
  }

  SECTION("a shift of vectors by a vector of distances")
  {
    const unsignedbv_typet u32{32};
    const constant_exprt four = from_integer(4, u32);
    const vector_typet v{u32, u8, four};
    const symbol_exprt xv{"x", v};
    REQUIRE(is_well_formed(shl_exprt{xv, symbol_exprt{"d", v}}));
    const vector_typet bv_vector{u32, bv_typet{8}, four};
    REQUIRE_FALSE(is_well_formed(shl_exprt{xv, symbol_exprt{"d", bv_vector}}));
  }
}
