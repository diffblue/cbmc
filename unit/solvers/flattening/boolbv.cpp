/*******************************************************************\

Module: Unit tests for boolbvt

Author: Daniel Kroening

\*******************************************************************/

/// \file
/// Unit tests for boolbvt

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/cout_message.h>
#include <util/mathematical_types.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/std_types.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

SCENARIO("boolbvt", "[core][solvers][flattening][boolbvt]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  GIVEN("A satisfiable bit-vector formula f")
  {
    satcheckt satcheck(message_handler);
    boolbvt boolbv(empty_namespace, satcheck, message_handler);

    unsignedbv_typet u32(32);
    boolbv << equal_exprt(symbol_exprt("x", u32), from_integer(10, u32));

    THEN("is indeed satisfiable")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }
    THEN("is unsatisfiable under an inconsistent assumption")
    {
      auto assumption =
        equal_exprt(symbol_exprt("x", u32), from_integer(11, u32));
      REQUIRE(
        boolbv(assumption) == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }
}

SCENARIO("boolbvt floor_mod", "[core][solvers][flattening][boolbvt]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  // the flattening of (a floor_mod b) = expected is satisfiable
  auto holds = [&](const exprt &a, const exprt &b, const exprt &expected)
  {
    satcheckt satcheck(message_handler);
    boolbvt boolbv(empty_namespace, satcheck, message_handler);
    boolbv << equal_exprt(floor_mod_exprt{a, b}, expected);
    return boolbv() == decision_proceduret::resultt::D_SATISFIABLE;
  };

  GIVEN("signed operands")
  {
    signedbv_typet s8(8);
    auto c = [&](int i) { return from_integer(i, s8); };

    THEN("the result has the sign of the divisor")
    {
      REQUIRE(holds(c(7), c(3), c(1)));
      REQUIRE(holds(c(-7), c(3), c(2)));
      REQUIRE(holds(c(7), c(-3), c(-2)));
      REQUIRE(holds(c(-7), c(-3), c(-1)));
      REQUIRE(holds(c(6), c(-3), c(0)));
      REQUIRE(holds(c(-6), c(3), c(0)));
      REQUIRE(holds(c(0), c(-3), c(0)));
    }

    THEN("it differs from the truncating mod for mixed signs")
    {
      REQUIRE_FALSE(holds(c(-7), c(3), c(-1)));
      REQUIRE_FALSE(holds(c(7), c(-3), c(1)));
    }

    THEN("it holds for symbolic operands")
    {
      // for a positive divisor, the result is never negative
      satcheckt satcheck(message_handler);
      boolbvt boolbv(empty_namespace, satcheck, message_handler);
      symbol_exprt x{"x", s8};
      boolbv << binary_relation_exprt{floor_mod_exprt{x, c(3)}, ID_lt, c(0)};
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }

  GIVEN("unsigned operands")
  {
    unsignedbv_typet u8(8);
    auto c = [&](int i) { return from_integer(i, u8); };

    THEN("the result is the remainder")
    {
      REQUIRE(holds(c(7), c(3), c(1)));
      REQUIRE(holds(c(250), c(7), c(5)));
      REQUIRE_FALSE(holds(c(7), c(3), c(2)));
    }
  }
}

SCENARIO(
  "boolbvt shifts by a constant distance",
  "[core][solvers][flattening][boolbvt]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  // the flattening of assumption && a != b is unsatisfiable
  auto equal_given =
    [&](const exprt &assumption, const exprt &a, const exprt &b)
  {
    satcheckt satcheck(message_handler);
    boolbvt boolbv(empty_namespace, satcheck, message_handler);
    boolbv << assumption;
    boolbv << notequal_exprt{a, b};
    return boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE;
  };
  auto equal = [&](const exprt &a, const exprt &b)
  { return equal_given(true_exprt{}, a, b); };

  const unsignedbv_typet u64{64};
  const integer_typet integer;
  const mp_integer two_to_31 = power(2, 31);

  GIVEN("an 8-bit Verilog operand, which has two literals per bit")
  {
    const symbol_exprt x{"x", bitvector_typet{ID_verilog_unsignedbv, 8}};

    THEN("a shift by 2^31 shifts out every bit, as a shift by 8 does")
    {
      REQUIRE(equal(
        shl_exprt{x, from_integer(two_to_31, u64)},
        shl_exprt{x, from_integer(8, u64)}));
      REQUIRE(equal(
        lshr_exprt{x, from_integer(two_to_31, u64)},
        lshr_exprt{x, from_integer(8, u64)}));
    }

    THEN("a rotate takes the distance modulo the width of 8")
    {
      REQUIRE(equal(
        shift_exprt{x, ID_rol, from_integer(two_to_31 + 1, integer)},
        shift_exprt{x, ID_rol, from_integer(1, integer)}));
      REQUIRE(equal(
        shift_exprt{x, ID_ror, from_integer(two_to_31 + 3, integer)},
        shift_exprt{x, ID_ror, from_integer(3, integer)}));
      REQUIRE(
        equal(shift_exprt{x, ID_rol, from_integer(two_to_31 + 8, integer)}, x));
    }
  }

  GIVEN("a 32-bit operand and negative distances")
  {
    const unsignedbv_typet u32{32};
    const signedbv_typet s32{32};
    const symbol_exprt x{"x", u32};
    const exprt width = from_integer(32, u64);

    THEN(
      "a bit-vector distance is read as its bit pattern, as the symbolic "
      "path reads it")
    {
      const symbol_exprt n{"n", s32};
      const equal_exprt n_is_minus_3{n, from_integer(-3, s32)};
      for(const irep_idt &id : {ID_shl, ID_lshr, ID_ashr, ID_rol, ID_ror})
      {
        REQUIRE(equal_given(
          n_is_minus_3,
          shift_exprt{x, id, from_integer(-3, s32)},
          shift_exprt{x, id, n}));
      }
      // 2^32 - 3 is at least the width
      REQUIRE(equal(shl_exprt{x, from_integer(-3, s32)}, shl_exprt{x, width}));
      REQUIRE(
        equal(ashr_exprt{x, from_integer(-1, s32)}, ashr_exprt{x, width}));
      // -5 as a 4-bit pattern is 11, less than the width
      REQUIRE(equal(
        shl_exprt{x, from_integer(-5, signedbv_typet{4})},
        shl_exprt{x, from_integer(11, u64)}));
      // 2^8 - 3 = 253 is 29 modulo 32
      REQUIRE(equal(
        shift_exprt{x, ID_rol, from_integer(-3, signedbv_typet{8})},
        shift_exprt{x, ID_rol, from_integer(29, u64)}));
      // 2^8 - 1 = 255 is 0 modulo 3
      const symbol_exprt x3{"x3", unsignedbv_typet{3}};
      REQUIRE(equal(
        shift_exprt{x3, ID_rol, from_integer(-1, signedbv_typet{8})}, x3));
    }

    THEN("a negative integer distance shifts out every bit")
    {
      REQUIRE(
        equal(shl_exprt{x, from_integer(-1, integer)}, shl_exprt{x, width}));
      // -2^40 is 0 modulo 2^32: it must not become a shift by 0
      REQUIRE(equal(
        lshr_exprt{x, from_integer(-power(2, 40), integer)},
        lshr_exprt{x, width}));
      REQUIRE(
        equal(ashr_exprt{x, from_integer(-3, integer)}, ashr_exprt{x, width}));
    }

    THEN("a rotate by a negative integer rotates by the remainder in 0 to 31")
    {
      REQUIRE(equal(
        shift_exprt{x, ID_rol, from_integer(-1, integer)},
        shift_exprt{x, ID_ror, from_integer(1, u64)}));
      // -(2^31 + 1) is 31 modulo 32
      REQUIRE(equal(
        shift_exprt{x, ID_ror, from_integer(-(two_to_31 + 1), integer)},
        shift_exprt{x, ID_rol, from_integer(1, u64)}));
      // -1 is 2 modulo 3
      const symbol_exprt x3{"x3", unsignedbv_typet{3}};
      REQUIRE(equal(
        shift_exprt{x3, ID_rol, from_integer(-1, integer)},
        shift_exprt{x3, ID_rol, from_integer(2, u64)}));
      // two literals per bit: -1 is 7 modulo 8
      const symbol_exprt v{"v", bitvector_typet{ID_verilog_unsignedbv, 8}};
      REQUIRE(equal(
        shift_exprt{v, ID_rol, from_integer(-1, integer)},
        shift_exprt{v, ID_rol, from_integer(7, u64)}));
    }
  }

  GIVEN("an operand of width 0")
  {
    const symbol_exprt x{"x", unsignedbv_typet{0}};
    satcheckt satcheck(message_handler);
    boolbvt boolbv(empty_namespace, satcheck, message_handler);

    THEN("shifts and rotates by a constant give no literals")
    {
      REQUIRE(boolbv.convert_bv(shl_exprt{x, from_integer(3, u64)}).empty());
      REQUIRE(boolbv.convert_bv(shift_exprt{x, ID_rol, from_integer(3, u64)})
                .empty());
      REQUIRE(
        boolbv.convert_bv(shift_exprt{x, ID_ror, from_integer(3, integer)})
          .empty());
    }
  }
}

SCENARIO(
  "boolbvt shifts by a symbolic integer distance",
  "[core][solvers][flattening][boolbvt]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  GIVEN("1 << n for a symbol n of type integer")
  {
    const unsignedbv_typet u8{8};
    const symbol_exprt n{"n", integer_typet{}};

    THEN("the result is not restricted to shifts and rotates by 0 and 1")
    {
      for(const irep_idt &id : {ID_shl, ID_rol})
      {
        satcheckt satcheck(message_handler);
        boolbvt boolbv(empty_namespace, satcheck, message_handler);
        boolbv << equal_exprt{
          shift_exprt{from_integer(1, u8), id, n}, from_integer(4, u8)};
        REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
      }
    }
  }
}

SCENARIO(
  "boolbvt convert_let with a byte_update in an unbounded array value",
  "[core][solvers][flattening][boolbvt]")
{
  // A let-bound symbol of unbounded array type whose value still contains a
  // byte_update operator must have that operator lowered before it is handed
  // to the array theory: boolbvt::convert_let computes a lowered value but,
  // before the fix, passed the un-lowered value to record_array_let_binding,
  // tripping `DATA_INVARIANT(false, "byte_update should be removed before
  // collect_arrays")` in collect_arrays.  This pins that fix.
  GIVEN("a let binding an unbounded array to a byte_update expression")
  {
    config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
    config.ansi_c.set_arch_spec_x86_64();
    satcheckt satcheck{null_message_handler};
    symbol_tablet symbol_table;
    namespacet ns{symbol_table};
    boolbvt boolbv{ns, satcheck, null_message_handler};

    const unsignedbv_typet u8{8};
    // non-constant size => unbounded array
    const array_typet array_type{u8, symbol_exprt{"N", size_type()}};
    const symbol_exprt a{"a", array_type};
    const symbol_exprt x{"x", u8};

    const symbol_exprt b{"b", array_type};
    const exprt array_value = byte_update_exprt{
      ID_byte_update_little_endian,
      b,
      from_integer(0, c_index_type()),
      x,
      /* bits_per_byte */ 8};

    const let_exprt let{
      a,
      array_value,
      equal_exprt{index_exprt{a, from_integer(0, c_index_type())}, x}};

    THEN("the let converts without tripping a DATA_INVARIANT")
    {
      boolbv << let;
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }
  }
}

/// Makes the value of the bits of a string-typed expression accessible.
class boolbv_string_valuet : public boolbvt
{
public:
  using boolbvt::boolbvt;

  /// \param number: the value of the bits
  /// \return the value of a string-typed expression whose bits hold
  ///   \p number
  exprt string_value(std::size_t number) const
  {
    return bv_get(bv_utils.build_constant(number, 32), string_typet{});
  }
};

SCENARIO(
  "boolbvt string values",
  "[core][solvers][flattening][boolbvt][string]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);
  satcheckt satcheck{message_handler};
  boolbv_string_valuet boolbv{empty_namespace, satcheck, message_handler};

  const string_typet string_type;
  const constant_exprt a{"a", string_type};

  GIVEN("string-typed symbols that differ from each other and from a constant")
  {
    const symbol_exprt s{"s", string_type};
    const symbol_exprt t{"t", string_type};
    boolbv << not_exprt{equal_exprt{s, t}};
    boolbv << not_exprt{equal_exprt{s, a}};
    boolbv << not_exprt{equal_exprt{t, a}};

    THEN("their values are different string constants other than the constant")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
      const exprt s_value = boolbv.get(s);
      const exprt t_value = boolbv.get(t);
      REQUIRE(s_value.is_constant());
      REQUIRE(t_value.is_constant());
      REQUIRE(s_value.type() == string_type);
      REQUIRE(t_value.type() == string_type);
      REQUIRE(s_value != t_value);
      REQUIRE(s_value != a);
      REQUIRE(t_value != a);
    }
  }

  GIVEN("the string constants \"a\" and \"?3\", which get the numbers 0 and 1")
  {
    const constant_exprt q3{"?3", string_type};
    boolbv.convert_bv(a);
    boolbv.convert_bv(q3);

    THEN("the numbers of the constants denote the constants")
    {
      REQUIRE(boolbv.string_value(0) == a);
      REQUIRE(boolbv.string_value(1) == q3);
    }

    THEN("other numbers denote other strings, a different one each")
    {
      REQUIRE(boolbv.string_value(2) == constant_exprt{"?2", string_type});
      REQUIRE(boolbv.string_value(3) == constant_exprt{"??3", string_type});
      REQUIRE(
        boolbv.string_value(0xffffffff) ==
        constant_exprt{"?4294967295", string_type});
    }
  }
}
