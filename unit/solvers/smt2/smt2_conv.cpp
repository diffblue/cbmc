// Author: Diffblue Ltd.

/// \file
/// Unit tests for smt2_convt

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/exception_utils.h>
#include <util/ieee_float.h>
#include <util/invariant.h>
#include <util/mathematical_expr.h>
#include <util/mathematical_types.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <solvers/smt2/smt2_conv.h>
#include <solvers/smt2/smt2_dec.h>
#include <testing-utils/invariant.h>
#include <testing-utils/use_catch.h>

#include <regex>

TEST_CASE(
  "smt2_convt::convert_identifier character escaping.",
  "[core][solvers][smt2]")
{
  const std::string no_escaping_characters =
    "abcdefghijklmnopqrstuvwxyz0123456789$";
  CHECK(
    smt2_convt::convert_identifier(no_escaping_characters) ==
    no_escaping_characters);
  CHECK(smt2_convt::convert_identifier("\\") == "|&92;|");
  CHECK(smt2_convt::convert_identifier("|") == "|&124;|");
  CHECK(smt2_convt::convert_identifier("&") == "&");
}

/// Helper: extract the "(assert ...)" line from SMT2 output of set_to
static std::string get_assert(const exprt &red_expr)
{
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out);
  conv.set_to(red_expr, true);
  std::string result = out.str();
  auto pos = result.find("(assert ");
  REQUIRE(pos != std::string::npos);
  // strip trailing newline
  auto end = result.find_last_not_of('\n');
  return result.substr(pos, end - pos + 1);
}

TEST_CASE("smt2_convt reduction operators", "[core][solvers][smt2]")
{
  unsignedbv_typet u2(2);
  symbol_exprt sym("x", u2);

  SECTION("reduction_and")
  {
    REQUIRE(get_assert(reduction_and_exprt{sym}) == "(assert (= x (_ bv3 2)))");
  }

  SECTION("reduction_nand")
  {
    REQUIRE(
      get_assert(reduction_nand_exprt{sym}) ==
      "(assert (not (= x (_ bv3 2))))");
  }

  SECTION("reduction_or")
  {
    REQUIRE(
      get_assert(reduction_or_exprt{sym}) == "(assert (not (= x (_ bv0 2))))");
  }

  SECTION("reduction_nor")
  {
    REQUIRE(get_assert(reduction_nor_exprt{sym}) == "(assert (= x (_ bv0 2)))");
  }

  SECTION("reduction_xor")
  {
    REQUIRE(
      get_assert(reduction_xor_exprt{sym}) ==
      "(assert (let ((?rop x)) "
      "(= (bvxor ((_ extract 0 0) ?rop) ((_ extract 1 1) ?rop)) #b1)))");
  }

  SECTION("reduction_xnor")
  {
    REQUIRE(
      get_assert(reduction_xnor_exprt{sym}) ==
      "(assert (not (let ((?rop x)) "
      "(= (bvxor ((_ extract 0 0) ?rop) ((_ extract 1 1) ?rop)) #b1))))");
  }

  SECTION("reduction_xor 1-bit")
  {
    symbol_exprt sym1("y", unsignedbv_typet(1));
    REQUIRE(get_assert(reduction_xor_exprt{sym1}) == "(assert (= y #b1))");
  }

  SECTION("reduction_and 1-bit")
  {
    symbol_exprt sym1("y", unsignedbv_typet(1));
    REQUIRE(
      get_assert(reduction_and_exprt{sym1}) == "(assert (= y (_ bv1 1)))");
  }

  SECTION("reduction_or 1-bit")
  {
    symbol_exprt sym1("y", unsignedbv_typet(1));
    REQUIRE(
      get_assert(reduction_or_exprt{sym1}) == "(assert (not (= y (_ bv0 1))))");
  }
}

/// Helper: extract the "(assert ...)" line under a solver configuration that
/// enables SMT-LIB datatypes (Z3/CVC5), so structs are *not* flattened.
static std::string get_assert_with_datatypes(const exprt &expr)
{
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_BV", smt2_convt::solvert::Z3, out);
  conv.set_to(expr, true);
  std::string result = out.str();
  auto pos = result.rfind("(assert ");
  REQUIRE(pos != std::string::npos);
  auto end = result.find_last_not_of('\n');
  return result.substr(pos, end - pos + 1);
}

TEST_CASE(
  "smt2_convt flattened overflow_result_exprt field order",
  "[core][solvers][smt2]")
{
  // overflow_result_exprt has struct type { value, overflow-<kind> }. Under a
  // solver without datatype support the struct is flattened into a bit-vector.
  // convert_struct, flatten2bv and convert_member all agree that the *first*
  // component -- "value" -- occupies the least-significant bits, so the
  // overflow flag has to be the *first* (most-significant) operand of the
  // concatenation. Getting this backwards makes ".value" read back as
  // (result << 1) | overflow_flag and ".overflow-*" read back as the top bit
  // of the truncated result, which is unsound in both directions.
  const unsignedbv_typet u8{8};
  const signedbv_typet s8{8};
  const symbol_exprt ua{"ua", u8}, ub{"ub", u8};
  const symbol_exprt sa{"sa", s8}, sb{"sb", s8};

  // Wrap in a notequal_exprt so set_to emits a plain assertion rather than a
  // definition, and so the emitted text covers the member accessor too.
  auto value_of = [](const exprt &overflow_result)
  {
    const auto &struct_type = to_struct_type(overflow_result.type());
    const auto &value = struct_type.components().front();
    return notequal_exprt{
      member_exprt{overflow_result, value.get_name(), value.type()},
      from_integer(0, value.type())};
  };

  SECTION("unsigned mult")
  {
    REQUIRE(
      get_assert(value_of(overflow_result_exprt{ua, ID_mult, ub})) ==
      "(assert (not (= ((_ extract 7 0) (let ((prod (bvmul "
      "((_ zero_extend 8) ua) ((_ zero_extend 8) ub)))) "
      "(concat (ite (bvuge prod (_ bv256 16)) #b1 #b0) "
      "((_ extract 7 0) prod)))) (_ bv0 8))))");
  }

  SECTION("signed mult")
  {
    REQUIRE(
      get_assert(value_of(overflow_result_exprt{sa, ID_mult, sb})) ==
      "(assert (not (= ((_ extract 7 0) (let ( (prod (bvmul "
      "((_ sign_extend 8) sa) ((_ sign_extend 8) sb)) )) "
      "(concat (ite (or (bvsge prod (_ bv128 16)) "
      "(bvslt prod (bvneg (_ bv128 16)))) #b1 #b0) "
      "((_ extract 7 0) prod)))) (_ bv0 8))))");
  }

  SECTION("signed plus")
  {
    REQUIRE(
      get_assert(value_of(overflow_result_exprt{sa, ID_plus, sb})) ==
      "(assert (not (= ((_ extract 7 0) (let ((?sum (bvadd "
      "((_ sign_extend 1) sa) ((_ sign_extend 1) sb)))) "
      "(concat (ite (not (= ((_ extract 8 8) ?sum) "
      "((_ extract 7 7) ?sum))) #b1 #b0) "
      "((_ extract 7 0) ?sum)))) (_ bv0 8))))");
  }

  SECTION("signed minus")
  {
    REQUIRE(
      get_assert(value_of(overflow_result_exprt{sa, ID_minus, sb})) ==
      "(assert (not (= ((_ extract 7 0) (let ((?sum (bvsub "
      "((_ sign_extend 1) sa) ((_ sign_extend 1) sb)))) "
      "(concat (ite (not (= ((_ extract 8 8) ?sum) "
      "((_ extract 7 7) ?sum))) #b1 #b0) "
      "((_ extract 7 0) ?sum)))) (_ bv0 8))))");
  }

  SECTION("unsigned plus already has the right layout")
  {
    // The extended sum is emitted as-is: the result is in the low `width` bits
    // and the carry-out is the most-significant bit, which is exactly the
    // flattening this back-end expects.
    REQUIRE(
      get_assert(value_of(overflow_result_exprt{ua, ID_plus, ub})) ==
      "(assert (not (= ((_ extract 7 0) (let ((?sum (bvadd "
      "((_ zero_extend 1) ua) ((_ zero_extend 1) ub))))"
      " ?sum)) (_ bv0 8))))");
  }

  SECTION("unsigned minus already has the right layout")
  {
    REQUIRE(
      get_assert(value_of(overflow_result_exprt{ua, ID_minus, ub})) ==
      "(assert (not (= ((_ extract 7 0) (let ((?sum (bvsub "
      "((_ zero_extend 1) ua) ((_ zero_extend 1) ub))))"
      " ?sum)) (_ bv0 8))))");
  }

  SECTION("boolean-only overflow expressions are unaffected")
  {
    // The plain *_overflow_exprt variants carry no result, so no struct is
    // built and no field order is involved. Pinned to show the refactoring of
    // the keep_result branches left these outputs alone.
    REQUIRE(
      get_assert(mult_overflow_exprt{ua, ub}) ==
      "(assert (let ((prod (bvmul ((_ zero_extend 8) ua) "
      "((_ zero_extend 8) ub)))) (bvuge prod (_ bv256 16))))");
    REQUIRE(
      get_assert(mult_overflow_exprt{sa, sb}) ==
      "(assert (let ( (prod (bvmul ((_ sign_extend 8) sa) "
      "((_ sign_extend 8) sb)) )) (or (bvsge prod (_ bv128 16)) "
      "(bvslt prod (bvneg (_ bv128 16))))))");
    REQUIRE(
      get_assert(plus_overflow_exprt{sa, sb}) ==
      "(assert (let ((?sum (bvadd ((_ sign_extend 1) sa) "
      "((_ sign_extend 1) sb)))) (not (= ((_ extract 8 8) ?sum) "
      "((_ extract 7 7) ?sum)))))");
    REQUIRE(
      get_assert(minus_overflow_exprt{ua, ub}) ==
      "(assert (let ((?sum (bvsub ((_ zero_extend 1) ua) "
      "((_ zero_extend 1) ub))))(= ((_ extract 8 8) ?sum)#b1)))");
  }

  SECTION("datatypes encoding is unaffected")
  {
    // With datatypes the struct is built with a constructor and read with a
    // selector, so no bit order is involved. Pinned here to make sure the
    // refactoring of the flattened path did not disturb it.
    REQUIRE(
      get_assert_with_datatypes(
        value_of(overflow_result_exprt{ua, ID_mult, ub})) ==
      "(assert (not (= (struct.0.value (let ((prod (bvmul "
      "((_ zero_extend 8) ua) ((_ zero_extend 8) ub)))) "
      "(mk-struct.0 ((_ extract 7 0) prod) "
      "(bvuge prod (_ bv256 16))))) (_ bv0 8))))");
  }
}

TEST_CASE("smt2_convt shift distance width handling", "[core][solvers][smt2]")
{
  // SMT-LIB bvshl/bvlshr/bvashr require the shift distance to have the same
  // width as the shifted operand. smt2_convt must bring the distance to that
  // width soundly.
  const unsignedbv_typet u8{8};
  const unsignedbv_typet u16{16};
  const signedbv_typet s8{8};
  const symbol_exprt x8{"x", u8};
  const symbol_exprt y8{"y", u8};
  const symbol_exprt d8{"d8", u8};
  const symbol_exprt d16{"d16", u16};
  const symbol_exprt sx8{"sx", s8};

  SECTION("equal widths: distance passed through")
  {
    REQUIRE(
      get_assert(equal_exprt{lshr_exprt{x8, d8}, y8}) ==
      "(assert (= (bvlshr x d8) y))");
  }

  SECTION("distance narrower than operand: zero-extend the distance")
  {
    const unsignedbv_typet u4{4};
    const symbol_exprt d4{"d4", u4};
    REQUIRE(
      get_assert(equal_exprt{lshr_exprt{x8, d4}, y8}) ==
      "(assert (= (bvlshr x ((_ zero_extend 4) d4)) y))");
  }

  SECTION("distance wider than operand (lshr): shift in wider width")
  {
    // Must NOT truncate the 16-bit distance to 8 bits; instead zero-extend
    // the operand to 16 bits, shift, and extract the low 8 bits.
    REQUIRE(
      get_assert(equal_exprt{lshr_exprt{x8, d16}, y8}) ==
      "(assert (= ((_ extract 7 0) (bvlshr ((_ zero_extend 8) x) d16)) y))");
  }

  SECTION("distance wider than operand (shl): shift in wider width")
  {
    REQUIRE(
      get_assert(equal_exprt{shl_exprt{x8, d16}, y8}) ==
      "(assert (= ((_ extract 7 0) (bvshl ((_ zero_extend 8) x) d16)) y))");
  }

  SECTION("distance wider than operand (ashr): sign-extend the operand")
  {
    REQUIRE(
      get_assert(equal_exprt{ashr_exprt{sx8, d16}, sx8}) ==
      "(assert (= ((_ extract 7 0) (bvashr ((_ sign_extend 8) sx) d16)) sx))");
  }

  SECTION("the shift, not the operand's type, decides how to extend")
  {
    REQUIRE(
      get_assert(equal_exprt{lshr_exprt{sx8, d16}, sx8}) ==
      "(assert (= ((_ extract 7 0) (bvlshr ((_ zero_extend 8) sx) d16)) sx))");
    REQUIRE(
      get_assert(equal_exprt{ashr_exprt{x8, d16}, y8}) ==
      "(assert (= ((_ extract 7 0) (bvashr ((_ sign_extend 8) x) d16)) y))");
  }

  SECTION("a bv operand is shifted like an unsigned one")
  {
    const symbol_exprt b8{"b", bv_typet{8}};
    REQUIRE(
      get_assert(equal_exprt{lshr_exprt{b8, d16}, b8}) ==
      "(assert (= ((_ extract 7 0) (bvlshr ((_ zero_extend 8) b) d16)) b))");
    REQUIRE(
      get_assert(equal_exprt{ashr_exprt{b8, d16}, b8}) ==
      "(assert (= ((_ extract 7 0) (bvashr ((_ sign_extend 8) b) d16)) b))");
  }

  SECTION("a signed distance is read as an unsigned number")
  {
    const symbol_exprt sd4{"sd4", signedbv_typet{4}};
    const symbol_exprt sd16{"sd16", signedbv_typet{16}};
    REQUIRE(
      get_assert(equal_exprt{shl_exprt{x8, sd4}, y8}) ==
      "(assert (= (bvshl x ((_ zero_extend 4) sd4)) y))");
    REQUIRE(
      get_assert(equal_exprt{shl_exprt{x8, sd16}, y8}) ==
      "(assert (= ((_ extract 7 0) (bvshl ((_ zero_extend 8) x) sd16)) y))");
  }

  SECTION("a bit-field distance is read as an unsigned number of its width")
  {
    const symbol_exprt bf3{"bf3", c_bit_field_typet{signedbv_typet{32}, 3}};
    const symbol_exprt bf12{
      "bf12", c_bit_field_typet{unsignedbv_typet{32}, 12}};
    REQUIRE(
      get_assert(equal_exprt{ashr_exprt{x8, bf3}, y8}) ==
      "(assert (= (bvashr x ((_ zero_extend 5) bf3)) y))");
    REQUIRE(
      get_assert(equal_exprt{lshr_exprt{x8, bf12}, y8}) ==
      "(assert (= ((_ extract 7 0) (bvlshr ((_ zero_extend 4) x) bf12)) y))");
  }
}

TEST_CASE("smt2_convt shift by a constant distance", "[core][solvers][smt2]")
{
  // A constant distance of at least the operand's width is replaced by that
  // width, and the shift is done at the operand's width.
  const unsignedbv_typet u8{8};
  const symbol_exprt x8{"x", u8};
  const symbol_exprt y8{"y", u8};

  SECTION("integer distances")
  {
    REQUIRE(
      get_assert(
        equal_exprt{lshr_exprt{x8, from_integer(3, integer_typet{})}, y8}) ==
      "(assert (= (bvlshr x (_ bv3 8)) y))");
    // 256 must not wrap around to a shift by 0
    REQUIRE(
      get_assert(
        equal_exprt{lshr_exprt{x8, from_integer(256, integer_typet{})}, y8}) ==
      "(assert (= (bvlshr x (_ bv8 8)) y))");
    REQUIRE(
      get_assert(equal_exprt{
        shl_exprt{x8, from_integer(4294967296, natural_typet{})}, y8}) ==
      "(assert (= (bvshl x (_ bv8 8)) y))");
  }

  SECTION("bit-vector distances keep the width of the operand")
  {
    const unsignedbv_typet u64{64};
    REQUIRE(
      get_assert(equal_exprt{shl_exprt{x8, from_integer(3, u64)}, y8}) ==
      "(assert (= (bvshl x (_ bv3 8)) y))");
    REQUIRE(
      get_assert(equal_exprt{ashr_exprt{x8, from_integer(300, u64)}, y8}) ==
      "(assert (= (bvashr x (_ bv8 8)) y))");
    const unsignedbv_typet u4{4};
    REQUIRE(
      get_assert(equal_exprt{shl_exprt{x8, from_integer(7, u4)}, y8}) ==
      "(assert (= (bvshl x (_ bv7 8)) y))");
  }

  SECTION("negative constant distances")
  {
    // a bit-vector distance is read as its bit pattern, a negative integer
    // counts as at least the width (see shift_exprt)
    const unsignedbv_typet u16{16};
    const symbol_exprt x16{"x", u16};
    const symbol_exprt y16{"y", u16};
    // -5 as a 4-bit pattern is 11
    REQUIRE(
      get_assert(equal_exprt{
        shl_exprt{x16, from_integer(-5, signedbv_typet{4})}, y16}) ==
      "(assert (= (bvshl x (_ bv11 16)) y))");
    // the integer -3 shifts out every bit
    REQUIRE(
      get_assert(
        equal_exprt{shl_exprt{x8, from_integer(-3, integer_typet{})}, y8}) ==
      "(assert (= (bvshl x (_ bv8 8)) y))");
    // so does the integer -256, whose low 8 bits alone would be a shift by 0
    REQUIRE(
      get_assert(
        equal_exprt{lshr_exprt{x8, from_integer(-256, integer_typet{})}, y8}) ==
      "(assert (= (bvlshr x (_ bv8 8)) y))");
    // -256 as a 16-bit pattern is 65280, which is capped at 8; its low 8 bits
    // alone would be a shift by 0
    REQUIRE(
      get_assert(equal_exprt{
        shl_exprt{x8, from_integer(-256, signedbv_typet{16})}, y8}) ==
      "(assert (= (bvshl x (_ bv8 8)) y))");
  }

  SECTION("bit-field distances")
  {
    // -1 as a 3-bit pattern is 7, also for a signed bit-field
    REQUIRE(
      get_assert(equal_exprt{
        shl_exprt{
          x8, from_integer(-1, c_bit_field_typet{signedbv_typet{32}, 3})},
        y8}) == "(assert (= (bvshl x (_ bv7 8)) y))");
    REQUIRE(
      get_assert(equal_exprt{
        lshr_exprt{
          x8, from_integer(9, c_bit_field_typet{unsignedbv_typet{32}, 12})},
        y8}) == "(assert (= (bvlshr x (_ bv8 8)) y))");
  }
}

TEST_CASE(
  "smt2_convt shift by a symbolic integer distance",
  "[core][solvers][smt2]")
{
  // A negative distance counts as at least the width, as does a distance of
  // at least the width; both shift by the width (see shift_exprt).
  const unsignedbv_typet u8{8};
  const symbol_exprt x8{"x", u8};
  const symbol_exprt y8{"y", u8};

  SECTION("an integer distance")
  {
    REQUIRE(
      get_assert(
        equal_exprt{shl_exprt{x8, symbol_exprt{"d", integer_typet{}}}, y8}) ==
      "(assert (= (let ((?sd d)) (bvshl x ((_ int2bv 8) "
      "(ite (and (<= 0 ?sd) (< ?sd 8)) ?sd 8)))) y))");
  }

  SECTION("a natural distance, and ashr")
  {
    REQUIRE(
      get_assert(
        equal_exprt{ashr_exprt{x8, symbol_exprt{"d", natural_typet{}}}, y8}) ==
      "(assert (= (let ((?sd d)) (bvashr x ((_ int2bv 8) "
      "(ite (and (<= 0 ?sd) (< ?sd 8)) ?sd 8)))) y))");
  }
}

TEST_CASE("smt2_convt::constant_shift_distance", "[core][solvers][smt2]")
{
  const std::optional<std::size_t> unbounded;

  SECTION("distances below the operand's width are kept")
  {
    REQUIRE(smt2_convt::constant_shift_distance(0, 64, 8) == 0);
    REQUIRE(smt2_convt::constant_shift_distance(3, 64, 8) == 3);
    REQUIRE(smt2_convt::constant_shift_distance(7, 4, 8) == 7);
    REQUIRE(smt2_convt::constant_shift_distance(3, unbounded, 8) == 3);
  }

  SECTION("distances of at least the operand's width are capped")
  {
    REQUIRE(smt2_convt::constant_shift_distance(8, 64, 8) == 8);
    REQUIRE(smt2_convt::constant_shift_distance(300, 64, 8) == 8);
    REQUIRE(smt2_convt::constant_shift_distance(power(2, 32), 64, 32) == 32);
    REQUIRE(
      smt2_convt::constant_shift_distance(power(2, 64) + 1, unbounded, 8) == 8);
  }

  SECTION("a negative bit-vector distance is read as its bit pattern")
  {
    // -5 as a 4-bit pattern is 11
    REQUIRE(smt2_convt::constant_shift_distance(-5, 4, 16) == 11);
    // -256 as a 16-bit pattern is 65280, which is capped at 8
    REQUIRE(smt2_convt::constant_shift_distance(-256, 16, 8) == 8);
  }

  SECTION("a negative integer distance counts as at least the width")
  {
    REQUIRE(smt2_convt::constant_shift_distance(-3, unbounded, 8) == 8);
    REQUIRE(smt2_convt::constant_shift_distance(-256, unbounded, 8) == 8);
    REQUIRE(
      smt2_convt::constant_shift_distance(-power(2, 32), unbounded, 32) == 32);
  }
}

TEST_CASE("smt2_convt rotate by a constant distance", "[core][solvers][smt2]")
{
  // The index is the distance modulo the width (see shift_exprt).
  const unsignedbv_typet u8{8};
  const unsignedbv_typet u64{64};
  const integer_typet integer;
  const symbol_exprt x8{"x", u8};
  const symbol_exprt y8{"y", u8};

  SECTION("distances of at least the width")
  {
    REQUIRE(
      get_assert(equal_exprt{
        shift_exprt{x8, ID_rol, from_integer(power(2, 32) + 1, u64)}, y8}) ==
      "(assert (= ((_ rotate_left 1) x) y))");
    REQUIRE(
      get_assert(equal_exprt{
        shift_exprt{x8, ID_ror, from_integer(power(2, 65) + 3, integer)},
        y8}) == "(assert (= ((_ rotate_right 3) x) y))");
  }

  SECTION("negative distances")
  {
    // -3 as an 8-bit pattern is 253, which is 5 modulo 8
    REQUIRE(
      get_assert(equal_exprt{
        shift_exprt{x8, ID_ror, from_integer(-3, signedbv_typet{8})}, y8}) ==
      "(assert (= ((_ rotate_right 5) x) y))");
    // the integer -1 is 7 modulo 8
    REQUIRE(
      get_assert(
        equal_exprt{shift_exprt{x8, ID_rol, from_integer(-1, integer)}, y8}) ==
      "(assert (= ((_ rotate_left 7) x) y))");
  }

  SECTION("bit-field distances")
  {
    // -1 as a 3-bit pattern is 7, which is 2 modulo 5, while -1 is 4 modulo 5
    const symbol_exprt x5{"x", unsignedbv_typet{5}};
    const symbol_exprt y5{"y", unsignedbv_typet{5}};
    REQUIRE(
      get_assert(equal_exprt{
        shift_exprt{
          x5,
          ID_ror,
          from_integer(-1, c_bit_field_typet{signedbv_typet{32}, 3})},
        y5}) == "(assert (= ((_ rotate_right 2) x) y))");
  }
}

TEST_CASE("smt2_convt::constant_rotate_distance", "[core][solvers][smt2]")
{
  const std::optional<std::size_t> unbounded;

  SECTION("the distance modulo the width")
  {
    REQUIRE(smt2_convt::constant_rotate_distance(3, 64, 8) == 3);
    REQUIRE(smt2_convt::constant_rotate_distance(8, 64, 8) == 0);
    REQUIRE(
      smt2_convt::constant_rotate_distance(power(2, 64) - 1, 64, 64) == 63);
    REQUIRE(
      smt2_convt::constant_rotate_distance(power(2, 65), unbounded, 7) == 4);
  }

  SECTION("a negative bit-vector distance is read as its bit pattern")
  {
    // 2^8 - 1 = 255 is 0 modulo 3
    REQUIRE(smt2_convt::constant_rotate_distance(-1, 8, 3) == 0);
    // 2^32 - 3 is 29 modulo 32
    REQUIRE(smt2_convt::constant_rotate_distance(-3, 32, 32) == 29);
  }

  SECTION("a negative integer distance gives its remainder")
  {
    REQUIRE(smt2_convt::constant_rotate_distance(-1, unbounded, 3) == 2);
    REQUIRE(smt2_convt::constant_rotate_distance(-1, unbounded, 8) == 7);
    REQUIRE(
      smt2_convt::constant_rotate_distance(-power(2, 32), unbounded, 3) == 2);
  }

  SECTION("an operand of width 0")
  {
    REQUIRE(smt2_convt::constant_rotate_distance(5, unbounded, 0) == 0);
  }
}

TEST_CASE("smt2_convt unsupported shifts", "[core][solvers][smt2]")
{
  const cbmc_invariants_should_throwt invariants_throw;

  const unsignedbv_typet u8{8};
  const symbol_exprt x8{"x", u8};

  SECTION("an operand that is not a bit-vector")
  {
    const symbol_exprt f{"f", ieee_float_spect::single_precision().to_type()};
    REQUIRE_THROWS_MATCHES(
      get_assert(equal_exprt{shl_exprt{f, symbol_exprt{"d", u8}}, f}),
      invariant_failedt,
      invariant_failure_containing("unsupported type for shl: floatbv"));
  }

  SECTION("a result that is wider than the operand")
  {
    shl_exprt shl{x8, symbol_exprt{"d", u8}};
    shl.type() = unsignedbv_typet{16};
    REQUIRE_THROWS_MATCHES(
      get_assert(equal_exprt{shl, symbol_exprt{"y", shl.type()}}),
      invariant_failedt,
      invariant_failure_containing("unsupported result width for shl"));
  }

  SECTION("a distance that is not a bit-vector or an integer")
  {
    REQUIRE_THROWS_MATCHES(
      get_assert(
        equal_exprt{shl_exprt{x8, symbol_exprt{"d", real_typet{}}}, x8}),
      invariant_failedt,
      invariant_failure_containing("unsupported distance type for shl: real"));
  }

  SECTION("a distance of type bv, which has no numeric interpretation")
  {
    const bv_typet bv8{8};
    const constant_exprt one{integer2bvrep(1, 8), bv8};
    REQUIRE_THROWS_MATCHES(
      get_assert(equal_exprt{shl_exprt{x8, symbol_exprt{"d", bv8}}, x8}),
      invariant_failedt,
      invariant_failure_containing("unsupported distance type for shl: bv"));
    REQUIRE_THROWS_MATCHES(
      get_assert(equal_exprt{lshr_exprt{x8, one}, x8}),
      invariant_failedt,
      invariant_failure_containing("unsupported distance type for lshr: bv"));
    REQUIRE_THROWS_MATCHES(
      get_assert(equal_exprt{shift_exprt{x8, ID_rol, one}, x8}),
      invariant_failedt,
      invariant_failure_containing("unsupported distance type for rol: bv"));
  }
}

TEST_CASE(
  "smt2_convt no unary concat for zero-width operand",
  "[core][solvers][smt2]")
{
  unsignedbv_typet u8{8};
  unsignedbv_typet u0{0};
  symbol_exprt x{"x", u8};
  symbol_exprt z{"z", u0};

  // concat of a zero-width and a non-zero-width operand should emit
  // the non-zero-width operand directly, not (concat x)
  concatenation_exprt concat{{z, x}, u8};
  REQUIRE(get_assert(equal_exprt{concat, x}) == "(assert (= x x))");
}

TEST_CASE("smt2_convt range encoding", "[core][solvers][smt2]")
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  null_message_handlert message_handler;
  smt2_dect smt2_dec(
    ns,
    "unit test",
    "",
    "QF_AUFBV",
    smt2_dect::solvert::Z3,
    "",
    message_handler);

  GIVEN("An unsatisfiable formula over range-typed variables")
  {
    integer_range_typet range_type{0, 2}; // {0,...,2}
    symbol_exprt a{"a", range_type};
    smt2_dec << notequal_exprt{a, from_integer(0, range_type)};
    smt2_dec << notequal_exprt{a, from_integer(1, range_type)};
    smt2_dec << notequal_exprt{a, from_integer(2, range_type)};

    THEN("the SMT2 solver says it's UNSAT")
    {
      REQUIRE(smt2_dec() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }
}

TEST_CASE(
  "smt2_convt::flatten2bv FPA-encoded float constant",
  "[core][solvers][smt2]")
{
  // Drive `flatten2bv` on a `floatbv` constant under a solver that
  // enables the SMT-LIB FloatingPoint theory (use_FPA_theory == true).
  // This pins the constant branch of the new flatten2bv handler:
  // the constant's IEEE-754 interchange bit pattern is emitted as a
  // bit-vector literal.  Without the fix, the back-end aborts here
  // with `INVARIANT(!use_FPA_theory, ...)`.
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  // CPROVER_SMT2 sets use_FPA_theory = true at construction time.
  smt2_convt conv{
    ns, "test", "", "QF_AUFBV", smt2_convt::solvert::CPROVER_SMT2, out};

  // double 1.0 -> 0x3FF0000000000000 = 4607182418800017408.
  ieee_float_valuet f{ieee_float_spect::double_precision()};
  f.from_double(1.0);
  const constant_exprt fp_const = f.to_expr();

  // Place the constant in a single-member union so that the back-end
  // takes a flat-of-float path:
  //   convert_typecast(union -> bv64)
  //     -> convert_expr(union_exprt)
  //     -> convert_union
  //     -> flatten2bv(float)  <- exercises the new code
  const union_typet u_type{
    {struct_union_typet::componentt{"d", fp_const.type()}}};
  const union_exprt u_expr{"d", fp_const, u_type};

  const unsignedbv_typet u64{64};
  const constant_exprt expected =
    from_integer(mp_integer{"4607182418800017408"}, u64);

  conv.set_to(equal_exprt{typecast_exprt{u_expr, u64}, expected}, true);

  REQUIRE(out.str().find("(_ bv4607182418800017408 64)") != std::string::npos);
}

TEST_CASE(
  "smt2_convt::flatten2bv FPA-encoded non-constant float",
  "[core][solvers][smt2]")
{
  // flatten2bv on a float that is not a constant, under a solver that uses
  // the SMT-LIB FloatingPoint theory. Without the fix, the back-end aborts
  // with UNEXPECTEDCASE("flatten2bv of a non-constant FPA-encoded float ...").
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  smt2_convt conv{
    ns, "test", "", "QF_AUFBV", smt2_convt::solvert::CPROVER_SMT2, out};

  const floatbv_typet float_type =
    ieee_float_spect::single_precision().to_type();
  const unsignedbv_typet u32{32};
  const symbol_exprt y{"y", u32};
  const union_typet u_type{{struct_union_typet::componentt{"f", float_type}}};

  SECTION("a float symbol")
  {
    // flatten2bv(x) uses a bit-vector defined via the bvfromfloat
    // round-trip.
    const symbol_exprt x{"x", float_type};
    const union_exprt u_expr{"f", x, u_type};
    conv.set_to(equal_exprt{typecast_exprt{u_expr, u32}, y}, true);
    // match the declaration, the constraint and the use of the bit-vector,
    // whatever its number
    const std::string smt = out.str();
    std::smatch declaration;
    REQUIRE(std::regex_search(
      smt,
      declaration,
      std::regex{R"(\(declare-fun (bvfromfloat\.[0-9]+) )"
                 R"(\(\) \(_ BitVec 32\)\))"}));
    const std::string bv = declaration[1];
    const std::string constraint = "(assert (= ((_ to_fp 8 24) " + bv + ")";
    const auto constraint_pos = smt.find(constraint);
    REQUIRE(constraint_pos != std::string::npos);
    // the float follows, possibly after white space
    const auto x_pos =
      smt.find_first_not_of(" ", constraint_pos + constraint.size());
    REQUIRE(smt.compare(x_pos, 3, "x))") == 0);
    REQUIRE(smt.find("(= " + bv + " y)") != std::string::npos);
  }

  SECTION("a bit-wise conversion from a bit-vector")
  {
    // flatten2bv of a float that is a bit-wise conversion of the bit-vector
    // b is b itself.
    const symbol_exprt b{"b", bv_typet{32}};
    const union_exprt u_expr{"f", typecast_exprt{b, float_type}, u_type};
    conv.set_to(equal_exprt{typecast_exprt{u_expr, u32}, y}, true);
    REQUIRE(out.str().find("bvfromfloat") == std::string::npos);
    REQUIRE(out.str().find("(= b y)") != std::string::npos);
  }
}

TEST_CASE(
  "smt2_convt flattens non-constant FPA-encoded float operands",
  "[core][solvers][smt2]")
{
  // Each of these expressions applies flatten2bv to a non-constant float
  // operand. find_symbols has to define a bit-vector for that operand first,
  // or flatten2bv fails its CHECK_RETURN.
  const cbmc_invariants_should_throwt invariants_throw;

  const floatbv_typet float_type =
    ieee_float_spect::single_precision().to_type();
  const symbol_exprt x{"x", float_type};
  const bv_typet bv32{32};
  const bv_typet bv64{64};
  const symbol_exprt b32{"b32", bv32};
  const symbol_exprt b64{"b64", bv64};
  const union_typet u_type{{struct_union_typet::componentt{"f", float_type}}};
  const struct_typet s_type{{struct_union_typet::componentt{"f", float_type}}};
  // flatten2bv recurses into the elements of arrays, and into the members of
  // structs when using datatypes
  array_typet a_type{float_type, from_integer(2, unsignedbv_typet{8})};
  a_type.index_type_nonconst() = unsignedbv_typet{8};
  const union_typet ua_type{{struct_union_typet::componentt{"a", a_type}}};
  const union_typet us_type{{struct_union_typet::componentt{"s", s_type}}};

  const std::vector<std::pair<std::string, exprt>> cases{
    {"union",
     equal_exprt{typecast_exprt{union_exprt{"f", x, u_type}, bv32}, b32}},
    {"union of an array",
     equal_exprt{
       typecast_exprt{
         union_exprt{"a", symbol_exprt{"a", a_type}, ua_type}, bv64},
       b64}},
    {"union of a struct",
     equal_exprt{
       typecast_exprt{
         union_exprt{"s", symbol_exprt{"s", s_type}, us_type}, bv32},
       b32}},
    {"with on a union",
     equal_exprt{
       typecast_exprt{
         with_exprt{symbol_exprt{"u", u_type}, member_designatort{"f"}, x},
         bv32},
       b32}},
    {"typecast of a struct",
     equal_exprt{typecast_exprt{struct_exprt{{x}, s_type}, bv32}, b32}},
    {"concatenation", equal_exprt{concatenation_exprt{{x, x}, bv64}, b64}},
    {"bitand", equal_exprt{multi_ary_exprt{ID_bitand, {x, x}, bv32}, b32}},
    {"bitor", equal_exprt{multi_ary_exprt{ID_bitor, {x, x}, bv32}, b32}},
    {"bitxor", equal_exprt{multi_ary_exprt{ID_bitxor, {x, x}, bv32}, b32}},
    {"bitxnor", equal_exprt{binary_exprt{x, ID_bitxnor, x, bv32}, b32}},
    {"bitnand", equal_exprt{binary_exprt{x, ID_bitnand, x, bv32}, b32}},
    {"bitnor", equal_exprt{binary_exprt{x, ID_bitnor, x, bv32}, b32}},
    {"extractbit", extractbit_exprt{x, 31}},
    {"extractbits", equal_exprt{extractbits_exprt{x, 0, bv32}, b32}},
    {"replication",
     equal_exprt{
       replication_exprt{from_integer(2, unsignedbv_typet{8}), x, bv64}, b64}},
    {"reduction_xor", reduction_xor_exprt{x}},
    {"reduction_xnor", reduction_xnor_exprt{x}}};

  for(const auto solver :
      {smt2_convt::solvert::CPROVER_SMT2, smt2_convt::solvert::CVC5})
  {
    for(const auto &[name, expr] : cases)
    {
      INFO(
        name
        << (solver == smt2_convt::solvert::CVC5 ? " (with datatypes)" : ""));
      symbol_tablet symbol_table;
      namespacet ns{symbol_table};
      std::ostringstream out;
      smt2_convt conv{ns, "test", "", "QF_AUFBV", solver, out};
      REQUIRE_NOTHROW(conv.set_to(expr, true));
    }
  }
}

TEST_CASE(
  "smt2_convt bits of an FPA-encoded float that depends on a bound variable",
  "[core][solvers][smt2]")
{
  // The bit-vector that encodes the bits of a float is declared at the top
  // level, which cannot refer to a variable bound by a quantifier.
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  smt2_convt conv{
    ns, "test", "", "QF_AUFBV", smt2_convt::solvert::CPROVER_SMT2, out};

  const floatbv_typet float_type =
    ieee_float_spect::single_precision().to_type();
  const symbol_exprt v{"v", float_type};
  const bv_typet bv32{32};
  const symbol_exprt y{"y", bv32};

  SECTION("a typecast to a bit-vector")
  {
    REQUIRE_THROWS_AS(
      conv.set_to(
        forall_exprt{v, equal_exprt{typecast_exprt{v, bv32}, y}}, true),
      unsupported_operation_exceptiont);
  }

  SECTION("a member of a union")
  {
    const union_typet u_type{{struct_union_typet::componentt{"f", float_type}}};
    REQUIRE_THROWS_AS(
      conv.set_to(
        forall_exprt{
          v, equal_exprt{typecast_exprt{union_exprt{"f", v, u_type}, bv32}, y}},
        true),
      unsupported_operation_exceptiont);
  }
}

/// Helper: build an application of a CPROVER string/regex built-in function
/// over the given SMT-LIB-native operands.
static function_application_exprt string_builtin_app(
  const irep_idt &fn,
  std::vector<exprt> args,
  const typet &codomain)
{
  std::vector<typet> domain;
  for(const auto &a : args)
    domain.push_back(a.type());
  return function_application_exprt{
    symbol_exprt{fn, mathematical_function_typet{domain, codomain}},
    std::move(args)};
}

TEST_CASE(
  "smt2_convt string and regex operator lowering",
  "[core][solvers][smt2]")
{
  const typet string_type{ID_string};
  const typet regex_type{ID_regex};
  const symbol_exprt s1{"s1", string_type};
  const symbol_exprt s2{"s2", string_type};

  SECTION("string literal escapes only the double quote")
  {
    // value is: a " b \ c  -- the backslash must stay literal. Wrap in a
    // boolean op so set_to does not attempt a (width-based) equality split.
    const constant_exprt c{"a\"b\\c", string_type};
    const auto contains_c = string_builtin_app(
      ID_cprover_string_contains_func, {s1, c}, bool_typet{});
    REQUIRE(
      get_assert(contains_c) == "(assert (str.contains s1 \"a\"\"b\\c\"))");
  }

  SECTION("concat lowers to str.++")
  {
    const auto concat =
      string_builtin_app(ID_cprover_string_concat_func, {s1, s2}, string_type);
    const auto contains_concat = string_builtin_app(
      ID_cprover_string_contains_func, {concat, s1}, bool_typet{});
    REQUIRE(
      get_assert(contains_concat) ==
      "(assert (str.contains (str.++ s1 s2) s1))");
  }

  SECTION("contains lowers to str.contains")
  {
    const auto contains = string_builtin_app(
      ID_cprover_string_contains_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(contains) == "(assert (str.contains s1 s2))");
  }

  SECTION("is_prefix lowers to str.prefixof")
  {
    const auto pref = string_builtin_app(
      ID_cprover_string_is_prefix_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(pref) == "(assert (str.prefixof s1 s2))");
  }

  SECTION("in_regex/to_regex lower to str.in_re/str.to_re")
  {
    const auto re =
      string_builtin_app(ID_cprover_string_to_regex_func, {s2}, regex_type);
    const auto in = string_builtin_app(
      ID_cprover_string_in_regex_func, {s1, re}, bool_typet{});
    REQUIRE(get_assert(in) == "(assert (str.in_re s1 (str.to_re s2)))");
  }

  SECTION("regex star lowers to re.*")
  {
    const auto re =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto star =
      string_builtin_app(ID_cprover_regex_star_func, {re}, regex_type);
    const auto in = string_builtin_app(
      ID_cprover_string_in_regex_func, {s2, star}, bool_typet{});
    REQUIRE(get_assert(in) == "(assert (str.in_re s2 (re.* (str.to_re s1))))");
  }

  SECTION("startswith/endswith swap operands to prefixof/suffixof")
  {
    const auto sw = string_builtin_app(
      ID_cprover_string_startswith_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(sw) == "(assert (str.prefixof s2 s1))");
    const auto ew = string_builtin_app(
      ID_cprover_string_endswith_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(ew) == "(assert (str.suffixof s2 s1))");
  }

  SECTION("is_empty lowers to equality with the empty string")
  {
    const auto empty =
      string_builtin_app(ID_cprover_string_is_empty_func, {s1}, bool_typet{});
    REQUIRE(get_assert(empty) == "(assert (= s1 \"\"))");
  }

  SECTION("index_of defaults the start offset to 0 / passes it through")
  {
    const typet int_type{ID_integer};
    // 2-arg form: offset padded with 0; wrapped so set_to sees a boolean.
    const auto idx2 =
      string_builtin_app(ID_cprover_string_index_of_func, {s1, s2}, int_type);
    const auto at2 =
      string_builtin_app(ID_cprover_string_char_at_func, {s1, idx2}, s1.type());
    const auto c2 = string_builtin_app(
      ID_cprover_string_contains_func, {at2, s1}, bool_typet{});
    REQUIRE(
      get_assert(c2) ==
      "(assert (str.contains (str.at s1 (str.indexof s1 s2 0)) s1))");
    // 3-arg form: explicit offset (here str.len s2) passed through.
    const auto len =
      string_builtin_app(ID_cprover_string_length_func, {s2}, int_type);
    const auto idx3 = string_builtin_app(
      ID_cprover_string_index_of_func, {s1, s2, len}, int_type);
    const auto at3 =
      string_builtin_app(ID_cprover_string_char_at_func, {s1, idx3}, s1.type());
    const auto c3 = string_builtin_app(
      ID_cprover_string_contains_func, {at3, s1}, bool_typet{});
    REQUIRE(
      get_assert(c3) ==
      "(assert (str.contains (str.at s1 (str.indexof s1 s2 (str.len s2))) "
      "s1))");
  }

  SECTION("regex opt/diff lower to re.opt/re.diff")
  {
    const auto re1 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto re2 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s2}, regex_type);
    const auto opt =
      string_builtin_app(ID_cprover_regex_opt_func, {re1}, regex_type);
    const auto in_opt = string_builtin_app(
      ID_cprover_string_in_regex_func, {s2, opt}, bool_typet{});
    REQUIRE(
      get_assert(in_opt) == "(assert (str.in_re s2 (re.opt (str.to_re s1))))");
    const auto diff =
      string_builtin_app(ID_cprover_regex_diff_func, {re1, re2}, regex_type);
    const auto in_diff = string_builtin_app(
      ID_cprover_string_in_regex_func, {s1, diff}, bool_typet{});
    REQUIRE(
      get_assert(in_diff) ==
      "(assert (str.in_re s1 (re.diff (str.to_re s1) (str.to_re s2))))");
  }

  SECTION("string operators substring/char_at/replace/length/equal")
  {
    const typet int_type{ID_integer};
    const exprt c0 = from_integer(0, int_type);
    const exprt c3 = from_integer(3, int_type);
    const auto substr = string_builtin_app(
      ID_cprover_string_substring_func, {s1, c0, c3}, string_type);
    const auto c_sub = string_builtin_app(
      ID_cprover_string_contains_func, {substr, s1}, bool_typet{});
    REQUIRE(
      get_assert(c_sub) == "(assert (str.contains (str.substr s1 0 3) s1))");

    const auto at =
      string_builtin_app(ID_cprover_string_char_at_func, {s1, c0}, string_type);
    const auto c_at = string_builtin_app(
      ID_cprover_string_contains_func, {at, s1}, bool_typet{});
    REQUIRE(get_assert(c_at) == "(assert (str.contains (str.at s1 0) s1))");

    const auto repl = string_builtin_app(
      ID_cprover_string_replace_func, {s1, s2, s1}, string_type);
    const auto c_repl = string_builtin_app(
      ID_cprover_string_contains_func, {repl, s2}, bool_typet{});
    REQUIRE(
      get_assert(c_repl) ==
      "(assert (str.contains (str.replace s1 s2 s1) s2))");

    const auto len =
      string_builtin_app(ID_cprover_string_length_func, {s2}, int_type);
    const auto at_len = string_builtin_app(
      ID_cprover_string_char_at_func, {s1, len}, string_type);
    const auto c_len = string_builtin_app(
      ID_cprover_string_contains_func, {at_len, s1}, bool_typet{});
    REQUIRE(
      get_assert(c_len) ==
      "(assert (str.contains (str.at s1 (str.len s2)) s1))");

    const auto eq =
      string_builtin_app(ID_cprover_string_equal_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(eq) == "(assert (= s1 s2))");
  }

  SECTION("regex range/concat/plus/union/inter/comp operators")
  {
    const auto re1 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto re2 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s2}, regex_type);
    auto in = [&](const exprt &re)
    {
      return string_builtin_app(
        ID_cprover_string_in_regex_func, {s1, re}, bool_typet{});
    };
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_range_func, {s1, s2}, regex_type))) ==
      "(assert (str.in_re s1 (re.range s1 s2)))");
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_concat_func, {re1, re2}, regex_type))) ==
      "(assert (str.in_re s1 (re.++ (str.to_re s1) (str.to_re s2))))");
    REQUIRE(
      get_assert(in(
        string_builtin_app(ID_cprover_regex_plus_func, {re1}, regex_type))) ==
      "(assert (str.in_re s1 (re.+ (str.to_re s1))))");
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_union_func, {re1, re2}, regex_type))) ==
      "(assert (str.in_re s1 (re.union (str.to_re s1) (str.to_re s2))))");
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_inter_func, {re1, re2}, regex_type))) ==
      "(assert (str.in_re s1 (re.inter (str.to_re s1) (str.to_re s2))))");
    REQUIRE(
      get_assert(in(
        string_builtin_app(ID_cprover_regex_comp_func, {re1}, regex_type))) ==
      "(assert (str.in_re s1 (re.comp (str.to_re s1))))");
  }

  SECTION("nullary regex operators all/allchar/none")
  {
    auto in = [&](const irep_idt &id)
    {
      return string_builtin_app(
        ID_cprover_string_in_regex_func,
        {s1, string_builtin_app(id, {}, regex_type)},
        bool_typet{});
    };
    REQUIRE(
      get_assert(in(ID_cprover_regex_all_func)) ==
      "(assert (str.in_re s1 re.all))");
    REQUIRE(
      get_assert(in(ID_cprover_regex_allchar_func)) ==
      "(assert (str.in_re s1 re.allchar))");
    REQUIRE(
      get_assert(in(ID_cprover_regex_none_func)) ==
      "(assert (str.in_re s1 re.none))");
  }

  SECTION("re.loop lowers to the indexed ((_ re.loop lo hi) r) operator")
  {
    const typet int_type{ID_integer};
    const auto re1 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto loop = string_builtin_app(
      ID_cprover_regex_loop_func,
      {re1, from_integer(2, int_type), from_integer(5, int_type)},
      regex_type);
    const auto in = string_builtin_app(
      ID_cprover_string_in_regex_func, {s1, loop}, bool_typet{});
    REQUIRE(
      get_assert(in) ==
      "(assert (str.in_re s1 ((_ re.loop 2 5) (str.to_re s1))))");
  }

  SECTION("refined-string (array) operand is rejected by the soundness guard")
  {
    // An application carrying the refined-string (char-array) representation
    // must not be lowered natively here -- it requires --refine-strings.
    const array_typet char_array{
      unsignedbv_typet{8}, from_integer(4, size_type())};
    const symbol_exprt arr{"arr", char_array};
    const auto contains = string_builtin_app(
      ID_cprover_string_contains_func, {arr, s2}, bool_typet{});
    REQUIRE_THROWS(get_assert(contains));
  }
}

TEST_CASE(
  "smt2_convt mathematical integer div/mod truncate toward zero",
  "[core][solvers][smt2]")
{
  const typet string_type{ID_string};
  const typet int_type{ID_integer};
  const symbol_exprt s1{"s1", string_type};

  // Wrap the (Int-returning) div/mod inside a boolean str.contains so set_to
  // emits a plain assertion we can pin exactly.
  auto in_str = [&](const exprt &idx)
  {
    const auto at = string_builtin_app(
      ID_cprover_string_char_at_func, {s1, idx}, string_type);
    return string_builtin_app(
      ID_cprover_string_contains_func, {at, s1}, bool_typet{});
  };

  SECTION("integer div truncates toward zero ((-3) div 2 is -1, not -2)")
  {
    const div_exprt d{from_integer(-3, int_type), from_integer(2, int_type)};
    REQUIRE(
      get_assert(in_str(d)) ==
      "(assert (str.contains (str.at s1 (let ((?da (- 3)) (?db 2)) (let ((?dq "
      "(div (ite (< ?da 0) (- ?da) ?da) (ite (< ?db 0) (- ?db) ?db)))) (ite (= "
      "(< ?da 0) (< ?db 0)) ?dq (- ?dq))))) s1))");
  }

  SECTION("integer mod takes the sign of the dividend ((-3) mod 2 is -1)")
  {
    const mod_exprt m{from_integer(-3, int_type), from_integer(2, int_type)};
    REQUIRE(
      get_assert(in_str(m)) ==
      "(assert (str.contains (str.at s1 (let ((?ma (- 3)) (?mb 2)) (let ((?mr "
      "(mod (ite (< ?ma 0) (- ?ma) ?ma) (ite (< ?mb 0) (- ?mb) ?mb)))) (ite (< "
      "?ma 0) (- ?mr) ?mr)))) s1))");
  }

  SECTION("natural div/mod use plain SMT-LIB div/mod")
  {
    const typet nat_type{ID_natural};
    const div_exprt d{from_integer(7, nat_type), from_integer(3, nat_type)};
    REQUIRE(
      get_assert(in_str(d)) ==
      "(assert (str.contains (str.at s1 (div 7 3)) s1))");
    const mod_exprt m{from_integer(7, nat_type), from_integer(3, nat_type)};
    REQUIRE(
      get_assert(in_str(m)) ==
      "(assert (str.contains (str.at s1 (mod 7 3)) s1))");
  }
}

TEST_CASE("smt2_convt floor_mod", "[core][solvers][smt2]")
{
  SECTION("signed bit-vectors use bvsmod, unsigned ones bvurem")
  {
    signedbv_typet s8(8);
    unsignedbv_typet u8(8);
    const symbol_exprt a{"a", s8}, b{"b", s8}, c{"c", u8}, d{"d", u8};
    REQUIRE(
      get_assert(equal_exprt{floor_mod_exprt{a, b}, from_integer(2, s8)}) ==
      "(assert (= (bvsmod a b) (_ bv2 8)))");
    REQUIRE(
      get_assert(equal_exprt{floor_mod_exprt{c, d}, from_integer(2, u8)}) ==
      "(assert (= (bvurem c d) (_ bv2 8)))");
  }

  SECTION("integers adjust SMT-LIB's Euclidean mod for a negative divisor")
  {
    const typet int_type{ID_integer};
    const symbol_exprt a{"a", int_type};
    REQUIRE(
      get_assert(equal_exprt{
        floor_mod_exprt{a, from_integer(-3, int_type)},
        from_integer(-2, int_type)}) ==
      "(assert (= (let ((?ma a) (?mb (- 3))) (let ((?mr (mod ?ma ?mb))) (ite "
      "(or (= ?mr 0) (> ?mb 0)) ?mr (+ ?mr ?mb)))) (- 2)))");
  }

  SECTION("naturals use plain SMT-LIB mod")
  {
    const typet nat_type{ID_natural};
    const symbol_exprt n{"n", nat_type};
    REQUIRE(
      get_assert(equal_exprt{
        floor_mod_exprt{n, from_integer(3, nat_type)},
        from_integer(1, nat_type)}) == "(assert (= (mod n 3) 1))");
  }
}

TEST_CASE(
  "smt2_convt rotate by a non-constant distance",
  "[core][solvers][smt2]")
{
  // The rotate is lowered to two shifts. The distance is read as an unsigned
  // number and taken modulo the width, at the wider of the two widths.
  const unsignedbv_typet u8{8};
  const symbol_exprt x8{"x", u8};
  const symbol_exprt y8{"y", u8};

  SECTION("a distance of the operand's width")
  {
    const std::string expected =
      "(assert (= (let ((?rot_x x) (?rot_d (bvurem d (_ bv8 8)))) "
      "(bvor (bvshl ?rot_x ?rot_d) "
      "(bvlshr ?rot_x (bvsub (_ bv8 8) ?rot_d)))) y))";
    REQUIRE(
      get_assert(equal_exprt{
        shift_exprt{x8, ID_rol, symbol_exprt{"d", u8}}, y8}) == expected);
  }

  SECTION("a wider signed distance")
  {
    const std::string expected =
      "(assert (= (let ((?rot_x x) "
      "(?rot_d ((_ extract 7 0) (bvurem d (_ bv8 16))))) "
      "(bvor (bvlshr ?rot_x ?rot_d) "
      "(bvshl ?rot_x (bvsub (_ bv8 8) ?rot_d)))) y))";
    REQUIRE(
      get_assert(equal_exprt{
        shift_exprt{x8, ID_ror, symbol_exprt{"d", signedbv_typet{16}}}, y8}) ==
      expected);
  }

  SECTION("a narrower distance and an operand of 5 bits")
  {
    const unsignedbv_typet u5{5};
    const std::string expected =
      "(assert (= (let ((?rot_x x) "
      "(?rot_d (bvurem ((_ zero_extend 2) d) (_ bv5 5)))) "
      "(bvor (bvshl ?rot_x ?rot_d) "
      "(bvlshr ?rot_x (bvsub (_ bv5 5) ?rot_d)))) y))";
    REQUIRE(
      get_assert(equal_exprt{
        shift_exprt{
          symbol_exprt{"x", u5},
          ID_rol,
          symbol_exprt{"d", unsignedbv_typet{3}}},
        symbol_exprt{"y", u5}}) == expected);
  }

  SECTION("a signed bit-field distance and an operand of 5 bits")
  {
    // read as the unsigned number of the 3 bits of the bit-field
    const unsignedbv_typet u5{5};
    const std::string expected =
      "(assert (= (let ((?rot_x x) "
      "(?rot_d (bvurem ((_ zero_extend 2) d) (_ bv5 5)))) "
      "(bvor (bvlshr ?rot_x ?rot_d) "
      "(bvshl ?rot_x (bvsub (_ bv5 5) ?rot_d)))) y))";
    REQUIRE(
      get_assert(equal_exprt{
        shift_exprt{
          symbol_exprt{"x", u5},
          ID_ror,
          symbol_exprt{"d", c_bit_field_typet{signedbv_typet{32}, 3}}},
        symbol_exprt{"y", u5}}) == expected);
  }

  SECTION("an integer distance")
  {
    // gives its remainder from 0 to the width minus 1: SMT-LIB's mod
    const std::string expected =
      "(assert (= (let ((?rot_x x) (?rot_d ((_ int2bv 8) (mod d 8)))) "
      "(bvor (bvshl ?rot_x ?rot_d) "
      "(bvlshr ?rot_x (bvsub (_ bv8 8) ?rot_d)))) y))";
    REQUIRE(
      get_assert(equal_exprt{
        shift_exprt{x8, ID_rol, symbol_exprt{"d", integer_typet{}}}, y8}) ==
      expected);
  }

  SECTION("a natural distance and an operand of 3 bits")
  {
    const unsignedbv_typet u3{3};
    const std::string expected =
      "(assert (= (let ((?rot_x x) (?rot_d ((_ int2bv 3) (mod d 3)))) "
      "(bvor (bvlshr ?rot_x ?rot_d) "
      "(bvshl ?rot_x (bvsub (_ bv3 3) ?rot_d)))) y))";
    REQUIRE(
      get_assert(equal_exprt{
        shift_exprt{
          symbol_exprt{"x", u3}, ID_ror, symbol_exprt{"d", natural_typet{}}},
        symbol_exprt{"y", u3}}) == expected);
  }
}

TEST_CASE("smt2_convt unsupported rotates", "[core][solvers][smt2]")
{
  const cbmc_invariants_should_throwt invariants_throw;

  const unsignedbv_typet u8{8};
  const symbol_exprt x8{"x", u8};
  const symbol_exprt d8{"d", u8};

  SECTION("an operand that is not a bit-vector")
  {
    const symbol_exprt f{"f", ieee_float_spect::single_precision().to_type()};
    REQUIRE_THROWS_MATCHES(
      get_assert(equal_exprt{shift_exprt{f, ID_rol, d8}, f}),
      invariant_failedt,
      invariant_failure_containing("unsupported type for rol: floatbv"));
  }

  SECTION("an operand of width 0")
  {
    const symbol_exprt x0{"x", unsignedbv_typet{0}};
    REQUIRE_THROWS_MATCHES(
      get_assert(
        equal_exprt{typecast_exprt{shift_exprt{x0, ID_ror, d8}, u8}, x8}),
      invariant_failedt,
      invariant_failure_containing("zero-width operand of ror"));
  }

  SECTION("a result that is wider than the operand")
  {
    shift_exprt rol{x8, ID_rol, d8};
    rol.type() = unsignedbv_typet{16};
    REQUIRE_THROWS_MATCHES(
      get_assert(equal_exprt{rol, symbol_exprt{"y", rol.type()}}),
      invariant_failedt,
      invariant_failure_containing("unsupported result width for rol"));
  }

  SECTION("a distance that is not a bit-vector or an integer")
  {
    REQUIRE_THROWS_MATCHES(
      get_assert(equal_exprt{
        shift_exprt{x8, ID_ror, symbol_exprt{"d", real_typet{}}}, x8}),
      invariant_failedt,
      invariant_failure_containing("unsupported distance type for ror: real"));
  }

  SECTION("a distance of type bv, which has no numeric interpretation")
  {
    REQUIRE_THROWS_MATCHES(
      get_assert(equal_exprt{
        shift_exprt{x8, ID_ror, symbol_exprt{"d", bv_typet{8}}}, x8}),
      invariant_failedt,
      invariant_failure_containing("unsupported distance type for ror: bv"));
  }
}

TEST_CASE(
  "smt2_convt declares a regex-typed value with the RegLan sort",
  "[core][solvers][smt2]")
{
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out);
  const symbol_exprt s{"s", typet{ID_string}};
  const symbol_exprt re{"re", typet{ID_regex}};
  const auto in =
    string_builtin_app(ID_cprover_string_in_regex_func, {s, re}, bool_typet{});
  conv.set_to(in, true);
  REQUIRE(out.str().find("RegLan") != std::string::npos);
}

/// Subclass exposing the protected \ref smt2_convt::walk_array_tree method so
/// the array-model parse direction can be exercised directly.
class array_tree_smt2_convt : public smt2_convt
{
public:
  using smt2_convt::smt2_convt;
  using smt2_convt::walk_array_tree;
};

/// Helper: build an irept node carrying just an id.
static irept smt_node(const irep_idt &id)
{
  irept node;
  node.id(id);
  return node;
}

TEST_CASE(
  "smt2_convt::walk_array_tree skips non-constant store indices",
  "[core][solvers][smt2]")
{
  // A solver may return an array model whose store term carries a
  // non-constant index (e.g. for unbounded or non-integer-keyed arrays).
  // walk_array_tree must skip such an entry rather than abort in
  // to_constant_expr, while still collecting the well-formed entries.
  //
  // Put invariants into throwing mode: without the is_constant() guard,
  // to_constant_expr fails via an INVARIANT that aborts the unit binary by
  // default; throwing mode turns that into an exception REQUIRE_NOTHROW can
  // report as a clean test failure.
  const cbmc_invariants_should_throwt invariants_throw;

  // The index is parsed against type.size().type(); a bool-typed size makes
  // a plain symbol index parse to a non-constant (nil) expression, which is
  // the case the guard handles. (parse_rec coerces arithmetic index types to
  // constants, so a non-constant index can only arise from a non-arithmetic
  // index type.)
  const signedbv_typet element_type{32};
  const array_typet array_type{element_type, symbol_exprt{"n", bool_typet{}}};

  // (as const <type> 0): a well-formed default entry, collected at index -1
  // without going through index parsing.
  irept as_const_header;
  as_const_header.get_sub().push_back(smt_node("as"));
  as_const_header.get_sub().push_back(smt_node("const"));
  as_const_header.get_sub().push_back(irept{}); // type info, unused here
  irept as_const_node;
  as_const_node.get_sub().push_back(as_const_header);
  as_const_node.get_sub().push_back(smt_node("0")); // default value 0

  // (store (as const <type> 0) x 7): the index "x" is a plain symbol, so it
  // parses to a non-constant under the bool-typed index type and must be
  // dropped.
  irept store_node;
  store_node.get_sub().push_back(smt_node("store"));
  store_node.get_sub().push_back(as_const_node);
  store_node.get_sub().push_back(smt_node("x")); // non-constant index
  store_node.get_sub().push_back(smt_node("7")); // value, must not survive

  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  array_tree_smt2_convt conv{
    ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out};

  std::unordered_map<int64_t, exprt> operands_map;
  REQUIRE_NOTHROW(conv.walk_array_tree(&operands_map, store_node, array_type));

  // The non-constant store was dropped; only the well-formed default remains.
  REQUIRE(operands_map.size() == 1);
  REQUIRE(operands_map.count(-1) == 1);
}

TEST_CASE(
  "smt2_convt::set_to of a self-referential equality",
  "[core][solvers][smt2]")
{
  // x == (x & y): a constraint on x, not a definition of x
  unsignedbv_typet u2(2);
  symbol_exprt x("x", u2), y("y", u2);

  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out);
  conv.set_to(equal_exprt{x, bitand_exprt{x, y}}, true);
  std::string result = out.str();

  // x must be declared, not defined in terms of itself
  REQUIRE(result.find("(define-fun x ") == std::string::npos);
  REQUIRE(result.find("(declare-fun x () (_ BitVec 2))") != std::string::npos);
  REQUIRE(result.find("(assert (= x (bvand x y)))") != std::string::npos);

  SECTION("an equality without self-reference is still a definition")
  {
    std::ostringstream out2;
    smt2_convt conv2(
      ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out2);
    symbol_exprt z("z", u2);
    conv2.set_to(equal_exprt{z, bitand_exprt{x, y}}, true);
    REQUIRE(
      out2.str().find("(define-fun z () (_ BitVec 2) (bvand x y))") !=
      std::string::npos);
  }
}

TEST_CASE(
  "smt2_convt range-to-range typecast with offset",
  "[core][solvers][smt2]")
{
  // Range values are stored as (value - from). A typecast between range
  // types with different lower bounds must adjust by (src_from - dest_from).
  // Without the fix, the offset is ignored.
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  null_message_handlert message_handler;
  smt2_dect smt2_dec(
    ns,
    "unit test",
    "",
    "QF_AUFBV",
    smt2_dect::solvert::Z3,
    "",
    message_handler);

  SECTION("typecast preserves abstract value across different lower bounds")
  {
    // range[5,7] has 3 elements stored as {0,1,2} for values {5,6,7}.
    // range[3,5] has 3 elements stored as {0,1,2} for values {3,4,5}.
    // Casting value 5 from range[5,7] (stored as 0) to range[3,5] must
    // yield stored representation 2 (= 5-3), not 0.
    const integer_range_typet src_type{5, 7};
    const integer_range_typet dest_type{3, 5};

    const symbol_exprt a{"a", src_type};
    smt2_dec << equal_exprt{a, from_integer(5, src_type)};

    const symbol_exprt b{"b", dest_type};
    smt2_dec << equal_exprt{b, typecast_exprt{a, dest_type}};

    // b must equal 5 in dest_type. Assert b != 5 and expect UNSAT.
    smt2_dec << notequal_exprt{b, from_integer(5, dest_type)};

    REQUIRE(smt2_dec() == decision_proceduret::resultt::D_UNSATISFIABLE);
  }

  SECTION("typecast from higher-offset to zero-based range")
  {
    const integer_range_typet src_type{10, 12};
    const integer_range_typet dest_type{0, 15};

    const symbol_exprt a{"a", src_type};
    smt2_dec << equal_exprt{a, from_integer(11, src_type)};

    const symbol_exprt b{"b", dest_type};
    smt2_dec << equal_exprt{b, typecast_exprt{a, dest_type}};

    smt2_dec << notequal_exprt{b, from_integer(11, dest_type)};

    REQUIRE(smt2_dec() == decision_proceduret::resultt::D_UNSATISFIABLE);
  }

  SECTION("typecast with offset exceeding the destination width")
  {
    // range[0,15] uses 4 bits, range[10,11] uses 1 bit; the offset of -10
    // must be reduced modulo 2^1.
    const integer_range_typet src_type{0, 15};
    const integer_range_typet dest_type{10, 11};

    const symbol_exprt a{"a", src_type};
    smt2_dec << equal_exprt{a, from_integer(11, src_type)};

    const symbol_exprt b{"b", dest_type};
    smt2_dec << equal_exprt{b, typecast_exprt{a, dest_type}};

    smt2_dec << notequal_exprt{b, from_integer(11, dest_type)};

    REQUIRE(smt2_dec() == decision_proceduret::resultt::D_UNSATISFIABLE);
  }
}

TEST_CASE(
  "smt2_convt extractbit with non-constant index uses bit-vector widening",
  "[core][solvers][smt2]")
{
  // extractbit(src, idx) shifts src right by idx and checks bit 0.
  // The shift operands must have the same width. The old code typecast the
  // index to the source TYPE (e.g. fixedbv), applying semantic conversion
  // instead of plain bit-vector widening, and truncated wide indices. The
  // fix zero-extends both operands to the wider of the two widths.

  SECTION("narrow unsignedbv index zero-extended for wider source")
  {
    // src: 16-bit unsignedbv symbol, idx: 8-bit unsignedbv symbol.
    // The index should be zero-extended from 8 to 16 bits.
    const unsignedbv_typet u16{16};
    const unsignedbv_typet u8{8};
    const symbol_exprt src{"src", u16};
    const symbol_exprt idx{"idx", u8};
    const extractbit_exprt eb{src, idx};

    const std::string smt = get_assert(eb);
    // Must contain zero_extend of 8 bits (16-8=8).
    CHECK(smt.find("zero_extend 8") != std::string::npos);
  }

  SECTION("fixedbv source with narrow index uses zero_extend, not typecast")
  {
    // src: 16-bit fixedbv (8 integer + 8 fraction), idx: 8-bit unsignedbv.
    // Old code: typecast idx to fixedbv, which scales by 2^8 (the
    // fraction bits), changing the bit pattern. New code: zero_extend
    // from 8 to 16 bits, preserving the bit pattern.
    fixedbv_typet fxtype;
    fxtype.set_width(16);
    fxtype.set_integer_bits(8);

    const symbol_exprt src{"src", fxtype};
    const symbol_exprt idx{"idx", unsignedbv_typet{8}};
    const extractbit_exprt eb{src, idx};

    const std::string smt = get_assert(eb);
    // Must contain zero_extend of 8 bits.
    CHECK(smt.find("zero_extend 8") != std::string::npos);
    // Must NOT contain bvmul (which fixedbv typecast produces for
    // fraction scaling).
    CHECK(smt.find("bvmul") == std::string::npos);
  }

  SECTION("out-of-range index yields false")
  {
    // src: 8-bit, idx: 32-bit. Truncating the index to 8 bits would turn
    // index 256 into index 0.
    symbol_tablet symbol_table;
    namespacet ns{symbol_table};
    null_message_handlert message_handler;
    smt2_dect smt2_dec(
      ns,
      "unit test",
      "",
      "QF_AUFBV",
      smt2_dect::solvert::Z3,
      "",
      message_handler);

    const symbol_exprt src{"src", unsignedbv_typet{8}};
    const symbol_exprt idx{"idx", unsignedbv_typet{32}};
    smt2_dec << equal_exprt{src, from_integer(255, src.type())};
    smt2_dec << equal_exprt{idx, from_integer(256, idx.type())};
    smt2_dec << extractbit_exprt{src, idx};

    REQUIRE(smt2_dec() == decision_proceduret::resultt::D_UNSATISFIABLE);
  }
}

TEST_CASE(
  "smt2_convt quotes datatype selectors of qualified components",
  "[core][solvers][smt2]")
{
  const struct_typet struct_type{
    {{"S::x", unsignedbv_typet{8}}, {"S::y", unsignedbv_typet{8}}}};
  const symbol_exprt s{"s", struct_type};
  const constant_exprt one = from_integer(1, unsignedbv_typet{8});

  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  smt2_convt conv{ns, "test", "", "QF_BV", smt2_convt::solvert::Z3, out};
  conv.set_to_true(equal_exprt{
    member_exprt{
      with_exprt{s, member_designatort{"S::x"}, one},
      "S::y",
      unsignedbv_typet{8}},
    one});
  const std::string result = out.str();

  // selector declaration
  CHECK(result.find("(|struct.0.S::x| (_ BitVec 8))") != std::string::npos);
  // update helper, which uses the selector of the retained component
  CHECK(
    result.find("(define-fun |update-struct.0.S::x| ") != std::string::npos);
  CHECK(result.find("(|struct.0.S::y| s)") != std::string::npos);
  // convert_member applied to convert_with
  CHECK(
    result.find("(|struct.0.S::y| (|update-struct.0.S::x| s ") !=
    std::string::npos);
}

/// An array type of \p size elements of type \p element_type with 8-bit
/// indices, which, unlike the default index type, does not depend on the
/// configuration.
/// \param element_type: type of the elements
/// \param size: number of elements
/// \return the array type
static array_typet
small_array_type(const typet &element_type, const std::size_t size)
{
  const unsignedbv_typet index_type{8};
  array_typet array_type{element_type, from_integer(size, index_type)};
  array_type.index_type_nonconst() = index_type;
  return array_type;
}

/// Converts the equality \p equal, whose left-hand side is a symbol, for
/// \p solver.
/// \param solver: the solver whose settings to use
/// \param equal: the equality
/// \return the SMT-LIB text that defines the symbol, without the
///   declarations of the symbols and types it uses
static std::string
smt2_definition(const smt2_convt::solvert solver, const equal_exprt &equal)
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  smt2_convt conv{ns, "test", "", "", solver, out};
  conv.set_to_true(equal);
  const std::string text = out.str();
  const std::string marker = "; set_to true (equal)\n";
  const auto pos = text.rfind(marker);
  REQUIRE(pos != std::string::npos);
  const auto end = text.find_last_not_of('\n');
  return text.substr(pos + marker.size(), end + 1 - pos - marker.size());
}

/// The SMT-LIB text that defines the symbol \p name of sort \p sort as
/// \p value, in the form that set_to uses for \p solver.
/// \param solver: the solver whose settings to use
/// \param name: the name of the symbol
/// \param sort: the sort of the symbol
/// \param value: the value of the symbol
/// \return the definition
static std::string smt2_defined_as(
  const smt2_convt::solvert solver,
  const std::string &name,
  const std::string &sort,
  const std::string &value)
{
  // set_to avoids define-fun when lambdas may occur in the value
  if(solver == smt2_convt::solvert::Z3)
  {
    return "(declare-fun " + name + " () " + sort + ")\n(assert (= " + name +
           " " + value + "))";
  }
  else
    return "(define-fun " + name + " () " + sort + " " + value + ")";
}

TEST_CASE("smt2_convt values without bits", "[core][solvers][smt2]")
{
  // Without datatypes, structs and unions are bit-vectors, in which arrays of
  // size zero and structs without members have no bits.
  const auto solver = smt2_convt::solvert::CPROVER_SMT2;
  const unsignedbv_typet u8{8};
  const array_typet empty_array = small_array_type(u8, 0);
  const array_exprt empty_array_value{{}, empty_array};
  const struct_typet empty{};
  // struct { u8 x; u8 z[0]; }
  const struct_typet gnu{{{"x", u8}, {"z", empty_array}}};
  // union { u8 z[0]; struct { } e; u32 i; }
  const union_typet padded{
    {{"z", empty_array}, {"e", empty}, {"i", unsignedbv_typet{32}}}};

  const symbol_exprt s{"s", gnu}, t{"t", gnu};
  const symbol_exprt u{"u", padded}, v{"v", padded};
  const symbol_exprt a{"a", empty_array};
  const symbol_exprt b{"b", bool_typet{}};
  const symbol_exprt i{"i", u8}, c{"c", u8};
  const member_exprt s_z{s, "z", empty_array};

  SECTION("a union literal of a member without bits is all padding")
  {
    CHECK(
      smt2_definition(
        solver, equal_exprt{u, union_exprt{"z", empty_array_value, padded}}) ==
      "(define-fun u () (_ BitVec 32) (_ bv0 32))");
    CHECK(
      smt2_definition(
        solver,
        equal_exprt{u, union_exprt{"e", struct_exprt{{}, empty}, padded}}) ==
      "(define-fun u () (_ BitVec 32) (_ bv0 32))");
  }

  SECTION("updating a member without bits keeps the struct or union")
  {
    CHECK(
      smt2_definition(
        solver,
        equal_exprt{
          t, with_exprt{s, member_designatort{"z"}, empty_array_value}}) ==
      "(define-fun t () (_ BitVec 8) s)");
    CHECK(
      smt2_definition(
        solver,
        equal_exprt{
          v, with_exprt{u, member_designatort{"z"}, empty_array_value}}) ==
      "(define-fun v () (_ BitVec 32) u)");
  }

  SECTION("elements of an array without bits are zero")
  {
    CHECK(
      smt2_definition(solver, equal_exprt{c, index_exprt{s_z, i}}) ==
      "(define-fun c () (_ BitVec 8) (_ bv0 8))");
  }

  SECTION("a conditional between an SMT-LIB array and one without bits")
  {
    const std::string zeros =
      "((as const (Array (_ BitVec 8) (_ BitVec 8))) (_ bv0 8))";
    CHECK(
      smt2_definition(
        solver, equal_exprt{c, index_exprt{if_exprt{b, a, s_z}, i}}) ==
      "(define-fun c () (_ BitVec 8) (select (ite b a " + zeros + ") i))");
    CHECK(
      smt2_definition(
        solver, equal_exprt{c, index_exprt{if_exprt{b, s_z, a}, i}}) ==
      "(define-fun c () (_ BitVec 8) (select (ite b " + zeros + " a) i))");
  }

  SECTION("a conditional between an SMT-LIB array and one with bits")
  {
    const array_typet one_array = small_array_type(u8, 1);
    const struct_typet one{{{"x", u8}, {"z", one_array}}};
    const symbol_exprt o{"o", one};
    const symbol_exprt a1{"a1", one_array};
    const std::string unflattened =
      "(let ((?ufop0 ((_ extract 15 8) o))) "
      "((as const (Array (_ BitVec 8) (_ BitVec 8))) "
      "((_ extract 7 0) ?ufop0)) )";
    CHECK(
      smt2_definition(
        solver,
        equal_exprt{
          c,
          index_exprt{if_exprt{b, a1, member_exprt{o, "z", one_array}}, i}}) ==
      "(define-fun c () (_ BitVec 8) (select (ite b a1 " + unflattened +
        ") i))");
  }
}

TEST_CASE(
  "smt2_convt values without bits in datatypes",
  "[core][solvers][smt2]")
{
  // With datatypes, structs are datatypes, in which an array of size zero is
  // a field, but unions remain bit-vectors, from which such fields are built.
  const unsignedbv_typet u8{8};
  const array_typet empty_array = small_array_type(u8, 0);
  // struct { u8 x; u8 z[0]; }
  const struct_typet gnu{{{"x", u8}, {"z", empty_array}}};
  // struct { struct { } e; u8 z[0]; }: no bits, but a field
  const struct_typet unit{{{"e", struct_typet{}}, {"z", empty_array}}};
  // union { u8 z[0]; struct gnu s; struct unit n; u32 i; }
  const union_typet holder{
    {{"z", empty_array}, {"s", gnu}, {"n", unit}, {"i", unsignedbv_typet{32}}}};

  const symbol_exprt h{"h", holder};
  const symbol_exprt i{"i", u8}, c{"c", u8};
  const member_exprt h_z{h, "z", empty_array};
  const member_exprt h_s_z{member_exprt{h, "s", gnu}, "z", empty_array};
  const member_exprt h_n_z{member_exprt{h, "n", unit}, "z", empty_array};

  SECTION("Z3 builds arrays without bits with lambda")
  {
    const auto solver = smt2_convt::solvert::Z3;
    CHECK(
      smt2_definition(solver, equal_exprt{c, index_exprt{h_z, i}}) ==
      "(declare-fun c () (_ BitVec 8))\n"
      "(assert (= c (select (lambda ((?zbidx0 (_ BitVec 8))) (_ bv0 8)) i)))");
    CHECK(
      smt2_definition(solver, equal_exprt{c, index_exprt{h_s_z, i}}) ==
      "(declare-fun c () (_ BitVec 8))\n"
      "(assert (= c (select (struct.0.z (let ((?ufop0 ((_ extract 7 0) h))) "
      "(mk-struct.0 ((_ extract 7 0) ?ufop0) "
      "(lambda ((?zbidx1 (_ BitVec 8))) (_ bv0 8))))) i)))");
    // the field e has no SMT-LIB term
    CHECK(
      smt2_definition(solver, equal_exprt{c, index_exprt{h_n_z, i}}) ==
      "(declare-fun c () (_ BitVec 8))\n"
      "(assert (= c (select (struct.0.z (mk-struct.0 "
      "(lambda ((?zbidx1 (_ BitVec 8))) (_ bv0 8)))) i)))");
  }

  SECTION("cvc5 builds arrays without bits with as const")
  {
    const auto solver = smt2_convt::solvert::CVC5;
    const std::string zeros =
      "((as const (Array (_ BitVec 8) (_ BitVec 8))) (_ bv0 8))";
    CHECK(
      smt2_definition(solver, equal_exprt{c, index_exprt{h_z, i}}) ==
      "(define-fun c () (_ BitVec 8) (select " + zeros + " i))");
    CHECK(
      smt2_definition(solver, equal_exprt{c, index_exprt{h_s_z, i}}) ==
      "(define-fun c () (_ BitVec 8) (select (struct.0.z "
      "(let ((?ufop0 ((_ extract 7 0) h))) "
      "(mk-struct.0 ((_ extract 7 0) ?ufop0) " +
        zeros + "))) i))");
    CHECK(
      smt2_definition(solver, equal_exprt{c, index_exprt{h_n_z, i}}) ==
      "(define-fun c () (_ BitVec 8) (select (struct.0.z (mk-struct.0 " +
        zeros + ")) i))");
  }
}

TEST_CASE(
  "smt2_convt unions holding datatypes with members without bits",
  "[core][solvers][smt2]")
{
  // Unions are bit-vectors also with datatypes. A datatype is flattened into
  // a union, and unflattened out of it, member by member, where the members
  // without bits have no bits to concatenate or to extract.
  const unsignedbv_typet u8{8};
  const array_typet empty_array = small_array_type(u8, 0);
  // struct { u8 x; struct { } e; u8 z[0]; u8 y; }
  const struct_typet pair{
    {{"x", u8}, {"e", struct_typet{}}, {"z", empty_array}, {"y", u8}}};
  // union { struct pair p; u32 i; }
  const union_typet holder{{{"p", pair}, {"i", unsignedbv_typet{32}}}};
  const symbol_exprt p{"p", pair}, q{"q", pair};
  const symbol_exprt g{"g", holder};

  for(const auto solver : {smt2_convt::solvert::Z3, smt2_convt::solvert::CVC5})
  {
    const std::string zeros =
      solver == smt2_convt::solvert::Z3
        ? "(lambda ((?zbidx1 (_ BitVec 8))) (_ bv0 8))"
        : "((as const (Array (_ BitVec 8) (_ BitVec 8))) (_ bv0 8))";
    CHECK(
      smt2_definition(solver, equal_exprt{g, union_exprt{"p", p, holder}}) ==
      smt2_defined_as(
        solver,
        "g",
        "(_ BitVec 32)",
        "(concat (_ bv0 16) (concat (struct.0.y p) (struct.0.x p)))"));
    CHECK(
      smt2_definition(solver, equal_exprt{q, member_exprt{g, "p", pair}}) ==
      smt2_defined_as(
        solver,
        "q",
        "struct.0",
        "(let ((?ufop0 ((_ extract 15 0) g))) (mk-struct.0 "
        "((_ extract 7 0) ?ufop0) " +
          zeros + " ((_ extract 15 8) ?ufop0)))"));
  }
}
