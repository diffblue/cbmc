// Author: Diffblue Ltd.

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/cout_message.h>
#include <util/mathematical_types.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>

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
    rowt{"shl", can_cast_expr<shl_overflow_exprt>},
    rowt{"/", can_cast_expr<div_overflow_exprt>});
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
  shl_overflow_exprt,
  div_overflow_exprt)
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

TEST_CASE("div_overflow expression lowering", "[core][util][expr]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  const integer_bitvector_typet type = GENERATE(
    integer_bitvector_typet{ID_signedbv, 8},
    integer_bitvector_typet{ID_unsignedbv, 8},
    integer_bitvector_typet{ID_signedbv, 1});

  SECTION(
    "For " + type.id_string() + "[" + std::to_string(type.get_width()) + "]")
  {
    const symbol_exprt a{"a", type};
    const symbol_exprt b{"b", type};
    const exprt lowered = div_overflow_exprt{a, b}.lower();

    // The quotient, computed one bit wider, is not representable in type.
    const integer_bitvector_typet wide_type{type.id(), type.get_width() + 1};
    const div_exprt quotient{
      typecast_exprt{a, wide_type}, typecast_exprt{b, wide_type}};
    const and_exprt overflow{
      notequal_exprt{b, from_integer(0, type)},
      or_exprt{
        binary_relation_exprt{
          quotient, ID_lt, from_integer(type.smallest(), wide_type)},
        binary_relation_exprt{
          quotient, ID_gt, from_integer(type.largest(), wide_type)}}};

    satcheckt satcheck{message_handler};
    boolbvt boolbv{empty_namespace, satcheck, message_handler};
    boolbv << notequal_exprt{lowered, overflow};
    REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
  }

  SECTION("The simplifier agrees with the lowering on constants")
  {
    const std::vector<integer_bitvector_typet> types{
      signedbv_typet{4}, unsignedbv_typet{4}};
    for(const auto &type : types)
    {
      for(mp_integer i = type.smallest(); i <= type.largest(); ++i)
      {
        for(mp_integer j = type.smallest(); j <= type.largest(); ++j)
        {
          const div_overflow_exprt div_overflow{
            from_integer(i, type), from_integer(j, type)};
          const exprt simplified = simplify_expr(div_overflow, empty_namespace);
          REQUIRE(simplified.is_constant());
          REQUIRE(
            simplified == simplify_expr(div_overflow.lower(), empty_namespace));
        }
      }
    }
  }
}

TEST_CASE("unary_minus_overflow expression lowering", "[core][util][expr]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  const std::vector<integer_bitvector_typet> types{
    signedbv_typet{8}, unsignedbv_typet{8}};
  for(const auto &type : types)
  {
    // the propositional encoding agrees with the lowering
    satcheckt satcheck{message_handler};
    boolbvt boolbv{empty_namespace, satcheck, message_handler};
    const unary_minus_overflow_exprt overflow{symbol_exprt{"a", type}};
    boolbv << notequal_exprt{overflow, overflow.lower()};
    REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);

    // and so does the simplifier on constants
    for(mp_integer i = type.smallest(); i <= type.largest(); ++i)
    {
      const unary_minus_overflow_exprt constant_overflow{from_integer(i, type)};
      const exprt simplified =
        simplify_expr(constant_overflow, empty_namespace);
      REQUIRE(simplified.is_constant());
      REQUIRE(
        simplified ==
        simplify_expr(constant_overflow.lower(), empty_namespace));
    }
  }
}

TEST_CASE("shl_overflow expression lowering", "[core][util][expr]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  const std::vector<integer_bitvector_typet> types{
    signedbv_typet{8}, unsignedbv_typet{8}};
  const std::vector<integer_bitvector_typet> distance_types{
    signedbv_typet{8}, unsignedbv_typet{8}, unsignedbv_typet{3}};
  for(const auto &type : types)
  {
    for(const auto &distance_type : distance_types)
    {
      // the propositional encoding agrees with the lowering
      satcheckt satcheck{message_handler};
      boolbvt boolbv{empty_namespace, satcheck, message_handler};
      const shl_overflow_exprt overflow{
        symbol_exprt{"a", type}, symbol_exprt{"d", distance_type}};
      boolbv << notequal_exprt{overflow, overflow.lower()};
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }

    // and so does the simplifier on constants
    const signedbv_typet distance_type{8};
    for(mp_integer i = type.smallest(); i <= type.largest(); ++i)
    {
      for(mp_integer d = distance_type.smallest(); d <= distance_type.largest();
          ++d)
      {
        const shl_overflow_exprt constant_overflow{
          from_integer(i, type), from_integer(d, distance_type)};
        const exprt simplified =
          simplify_expr(constant_overflow, empty_namespace);
        REQUIRE(simplified.is_constant());
        REQUIRE(
          simplified ==
          simplify_expr(constant_overflow.lower(), empty_namespace));
      }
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
