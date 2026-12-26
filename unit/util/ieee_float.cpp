/*******************************************************************\

Module: Unit tests for util/ieee_float

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/floatbv_expr.h>
#include <util/ieee_float.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <testing-utils/use_catch.h>

#include <limits>

TEST_CASE("Make an IEEE 754 one", "[core][util][ieee_float]")
{
  auto spec = ieee_float_spect::single_precision();
  REQUIRE(ieee_floatt::one(spec) == 1);
}

TEST_CASE("round_to_integral", "[unit][util][ieee_float]")
{
  auto from_double = [](double d) -> ieee_float_valuet
  {
    ieee_float_valuet v;
    v.from_double(d);
    return v;
  };

  auto round_to_integral =
    [](ieee_float_valuet op, ieee_floatt::rounding_modet rm) {
      return ieee_floatt{op, rm}.round_to_integral();
    };

  const auto dp = ieee_float_spect::double_precision();

  const auto NaN = ieee_float_valuet::NaN(dp);
  const auto plus_inf = ieee_float_valuet::plus_infinity(dp);
  const auto minus_inf = ieee_float_valuet::minus_infinity(dp);
  const auto dmax = std::numeric_limits<double>::max();

  const auto up = ieee_floatt::ROUND_TO_PLUS_INF;

  REQUIRE(round_to_integral(NaN, up) == NaN);
  REQUIRE(round_to_integral(plus_inf, up) == plus_inf);
  REQUIRE(round_to_integral(minus_inf, up) == minus_inf);
  REQUIRE(round_to_integral(from_double(0), up) == 0);
  REQUIRE(round_to_integral(from_double(-0.0), up) == -0.0);
  REQUIRE(round_to_integral(from_double(1), up) == 1);
  REQUIRE(round_to_integral(from_double(0.1), up) == 1);
  REQUIRE(round_to_integral(from_double(-0.1), up) == -0.0);
  REQUIRE(round_to_integral(from_double(0.5), up) == 1);
  REQUIRE(round_to_integral(from_double(0.49999999), up) == 1);
  REQUIRE(round_to_integral(from_double(0.500000001), up) == 1);
  REQUIRE(round_to_integral(from_double(10.1), up) == 11);
  REQUIRE(round_to_integral(from_double(-10.1), up) == -10);
  REQUIRE(round_to_integral(from_double(0x1.0p+52), up) == 0x1.0p+52);
  REQUIRE(round_to_integral(from_double(dmax), up) == dmax);

  const auto down = ieee_floatt::ROUND_TO_MINUS_INF;

  REQUIRE(round_to_integral(NaN, down) == NaN);
  REQUIRE(round_to_integral(plus_inf, down) == plus_inf);
  REQUIRE(round_to_integral(minus_inf, down) == minus_inf);
  REQUIRE(round_to_integral(from_double(0), down) == 0);
  REQUIRE(round_to_integral(from_double(-0.0), down) == -0.0);
  REQUIRE(round_to_integral(from_double(1), down) == 1);
  REQUIRE(round_to_integral(from_double(0.1), down) == 0);
  REQUIRE(round_to_integral(from_double(-0.1), down) == -1);
  REQUIRE(round_to_integral(from_double(0.5), down) == 0);
  REQUIRE(round_to_integral(from_double(0.49999999), down) == 0);
  REQUIRE(round_to_integral(from_double(0.500000001), down) == 0);
  REQUIRE(round_to_integral(from_double(10.1), down) == 10);
  REQUIRE(round_to_integral(from_double(-10.1), down) == -11);
  REQUIRE(round_to_integral(from_double(0x1.0p+52), down) == 0x1.0p+52);
  REQUIRE(round_to_integral(from_double(dmax), down) == dmax);

  const auto even = ieee_floatt::ROUND_TO_EVEN;

  REQUIRE(round_to_integral(NaN, even) == NaN);
  REQUIRE(round_to_integral(plus_inf, even) == plus_inf);
  REQUIRE(round_to_integral(minus_inf, even) == minus_inf);
  REQUIRE(round_to_integral(from_double(0), even) == 0);
  REQUIRE(round_to_integral(from_double(-0.0), even) == -0.0);
  REQUIRE(round_to_integral(from_double(1), even) == 1);
  REQUIRE(round_to_integral(from_double(0.1), even) == 0);
  REQUIRE(round_to_integral(from_double(-0.1), even) == -0.0);
  REQUIRE(round_to_integral(from_double(0.5), even) == 0);
  REQUIRE(round_to_integral(from_double(0.49999999), even) == 0);
  REQUIRE(round_to_integral(from_double(0.500000001), even) == 1);
  REQUIRE(round_to_integral(from_double(10.1), even) == 10);
  REQUIRE(round_to_integral(from_double(-10.1), even) == -10);
  REQUIRE(round_to_integral(from_double(0x1.0p+52), even) == 0x1.0p+52);
  REQUIRE(round_to_integral(from_double(dmax), even) == dmax);

  const auto zero = ieee_floatt::ROUND_TO_ZERO;

  REQUIRE(round_to_integral(NaN, zero) == NaN);
  REQUIRE(round_to_integral(plus_inf, zero) == plus_inf);
  REQUIRE(round_to_integral(minus_inf, zero) == minus_inf);
  REQUIRE(round_to_integral(from_double(0), zero) == 0);
  REQUIRE(round_to_integral(from_double(-0.0), zero) == -0.0);
  REQUIRE(round_to_integral(from_double(1), zero) == 1);
  REQUIRE(round_to_integral(from_double(0.1), zero) == 0);
  REQUIRE(round_to_integral(from_double(-0.1), zero) == -0.0);
  REQUIRE(round_to_integral(from_double(0.5), zero) == 0);
  REQUIRE(round_to_integral(from_double(0.49999999), zero) == 0);
  REQUIRE(round_to_integral(from_double(0.500000001), zero) == 0);
  REQUIRE(round_to_integral(from_double(10.1), zero) == 10);
  REQUIRE(round_to_integral(from_double(-10.1), zero) == -10);
  REQUIRE(round_to_integral(from_double(0x1.0p+52), zero) == 0x1.0p+52);
  REQUIRE(round_to_integral(from_double(dmax), zero) == dmax);

  const auto away = ieee_floatt::ROUND_TO_AWAY;

  REQUIRE(round_to_integral(NaN, away) == NaN);
  REQUIRE(round_to_integral(plus_inf, away) == plus_inf);
  REQUIRE(round_to_integral(minus_inf, away) == minus_inf);
  REQUIRE(round_to_integral(from_double(0), away) == 0);
  REQUIRE(round_to_integral(from_double(-0.0), away) == -0.0);
  REQUIRE(round_to_integral(from_double(1), away) == 1);
  REQUIRE(round_to_integral(from_double(0.1), away) == 0);
  REQUIRE(round_to_integral(from_double(-0.1), away) == -0.0);
  REQUIRE(round_to_integral(from_double(0.5), away) == 1);
  REQUIRE(round_to_integral(from_double(0.49999999), away) == 0);
  REQUIRE(round_to_integral(from_double(0.500000001), away) == 1);
  REQUIRE(round_to_integral(from_double(10.1), away) == 10);
  REQUIRE(round_to_integral(from_double(-10.1), away) == -10);
  REQUIRE(round_to_integral(from_double(0x1.0p+52), away) == 0x1.0p+52);
  REQUIRE(round_to_integral(from_double(dmax), away) == dmax);
}

TEST_CASE(
  "ieee_float_valuet to_double / to_float round-trip",
  "[core][util][ieee_float]")
{
  auto from_double = [](double d) -> ieee_float_valuet
  {
    ieee_float_valuet v;
    v.from_double(d);
    return v;
  };
  auto from_float = [](float f) -> ieee_float_valuet
  {
    ieee_float_valuet v;
    v.from_float(f);
    return v;
  };

  SECTION("to_double is a bit-exact reinterpretation")
  {
    REQUIRE(from_double(0.0).to_double() == 0.0);
    REQUIRE(from_double(1.0).to_double() == 1.0);
    REQUIRE(from_double(-2.5).to_double() == -2.5);
    REQUIRE(from_double(3.14159).to_double() == 3.14159);
    REQUIRE(
      from_double(std::numeric_limits<double>::infinity()).to_double() ==
      std::numeric_limits<double>::infinity());
    REQUIRE(
      from_double(std::numeric_limits<double>::max()).to_double() ==
      std::numeric_limits<double>::max());
  }

  SECTION("to_float is a bit-exact reinterpretation")
  {
    REQUIRE(from_float(0.0f).to_float() == 0.0f);
    REQUIRE(from_float(1.0f).to_float() == 1.0f);
    REQUIRE(from_float(-2.5f).to_float() == -2.5f);
    REQUIRE(
      from_float(std::numeric_limits<float>::infinity()).to_float() ==
      std::numeric_limits<float>::infinity());
  }
}

TEST_CASE(
  "ieee_float_valuet to_integer truncates towards zero",
  "[core][util][ieee_float]")
{
  auto from_double = [](double d) -> ieee_float_valuet
  {
    ieee_float_valuet v;
    v.from_double(d);
    return v;
  };

  // to_integer always rounds towards zero (truncation), independent of any
  // rounding mode -- this is the caveat that justifies it living on
  // ieee_float_valuet rather than ieee_floatt.
  SECTION("positive values truncate down")
  {
    REQUIRE(from_double(0.0).to_integer() == 0);
    REQUIRE(from_double(0.9).to_integer() == 0);
    REQUIRE(from_double(1.0).to_integer() == 1);
    REQUIRE(from_double(3.9).to_integer() == 3);
    REQUIRE(from_double(1e10).to_integer() == 10000000000);
  }

  SECTION("negative values truncate towards zero, not down")
  {
    REQUIRE(from_double(-0.0).to_integer() == 0);
    REQUIRE(from_double(-0.9).to_integer() == 0);
    REQUIRE(from_double(-1.0).to_integer() == -1);
    // truncation towards zero gives -3, not -4 (which round-to-minus-infinity
    // would give)
    REQUIRE(from_double(-3.9).to_integer() == -3);
    REQUIRE(from_double(-1e10).to_integer() == -10000000000);
  }

  SECTION("NaN and infinities map to zero")
  {
    const auto dp = ieee_float_spect::double_precision();
    REQUIRE(ieee_float_valuet::NaN(dp).to_integer() == 0);
    REQUIRE(ieee_float_valuet::plus_infinity(dp).to_integer() == 0);
    REQUIRE(ieee_float_valuet::minus_infinity(dp).to_integer() == 0);
  }
}

TEST_CASE(
  "ieee_float_spect: x86 extended specs",
  "[core][util][ieee_float][x86_extended]")
{
  // The 80-bit value contains 1 sign + 15 exponent + 1 explicit integer
  // bit + 63 fraction bits.  Storage may add padding to reach 96 or 128
  // bits.

  const auto x86_80 = ieee_float_spect::x86_80();
  REQUIRE(x86_80.f == 63);
  REQUIRE(x86_80.e == 15);
  REQUIRE(x86_80.x86_extended);
  REQUIRE(x86_80.value_width() == 80);
  REQUIRE(x86_80.width() == 80);

  const auto x86_96 = ieee_float_spect::x86_96();
  REQUIRE(x86_96.f == 63);
  REQUIRE(x86_96.e == 15);
  REQUIRE(x86_96.x86_extended);
  REQUIRE(x86_96.value_width() == 80);
  REQUIRE(x86_96.width() == 96);

  const auto x86_128 = ieee_float_spect::x86_128();
  REQUIRE(x86_128.f == 63);
  REQUIRE(x86_128.e == 15);
  REQUIRE(x86_128.x86_extended);
  REQUIRE(x86_128.value_width() == 80);
  REQUIRE(x86_128.width() == 128);

  // The bias is 2^(e-1)-1 = 16383.
  REQUIRE(x86_128.bias() == 16383);

  for(const auto &spec : {x86_80, x86_96, x86_128})
  {
    // The bit positions of the J-bit, of the exponent, and of the sign.
    REQUIRE(spec.integer_bit_index() == 63);
    REQUIRE(spec.exponent_lsb() == 64);
    REQUIRE(spec.sign_index() == 79);

    // floatbv_typet::get_e() agrees with the exponent width, and the spec
    // survives the round trip through the type.
    const floatbv_typet type = spec.to_type();
    REQUIRE(type.get_e() == ieee_float_spect::x86_extended_exponent_width);
    REQUIRE(ieee_float_spect{type} == spec);
  }

  const auto dp = ieee_float_spect::double_precision();
  REQUIRE(dp.exponent_lsb() == 52);
  REQUIRE(dp.sign_index() == 63);
}

TEST_CASE(
  "ieee_float_valuet: pack/unpack on x86 80-bit extended (all storage widths)",
  "[core][util][ieee_float][x86_extended]")
{
  // Reference encodings of x86 `long double` values, as bytes in memory
  // (little endian), which follow from the definition of the format: sign,
  // 15-bit exponent with bias 16383, explicit integer bit, and 63 fraction
  // bits.  The 80-bit value pattern is the same across all three storage
  // widths; only the padding differs.
  //
  //   1.0L  -> 00 00 00 00 00 00 00 80 ff 3f [+ 0, 2, or 6 pad bytes]
  //   -1.0L -> 00 00 00 00 00 00 00 80 ff bf [+ 0, 2, or 6 pad bytes]
  //   2.0L  -> 00 00 00 00 00 00 00 80 00 40 [+ 0, 2, or 6 pad bytes]
  //   0.5L  -> 00 00 00 00 00 00 00 80 fe 3f [+ 0, 2, or 6 pad bytes]
  //   0.0L  -> 00 00 00 00 00 00 00 00 00 00 [+ 0, 2, or 6 pad bytes]
  //
  // pack() writes zeros to the padding, so the mp_integer representation is
  // just the bottom 80 bits of the value, regardless of whether the storage
  // container is 80, 96 or 128 bits.

  auto from_hex = [](const char *hex) -> mp_integer
  { return string2integer(hex, 16); };

  // The bottom 80 bits of each reference value, written as a hex
  // big-endian word.  These are reused for x86_80, x86_96 and x86_128
  // because pack() writes zeros to the padding above the value bits.
  const mp_integer one_80 = from_hex("3FFF8000000000000000");
  const mp_integer neg_one_80 = from_hex("BFFF8000000000000000");
  const mp_integer two_80 = from_hex("40008000000000000000");
  const mp_integer half_80 = from_hex("3FFE8000000000000000");
  const mp_integer zero_80 = 0;

  // Smallest positive denormal: J=0, exp=0, frac=1.  Hardware encodes
  // this as 80 bits with the low fraction bit set and the J-bit clear,
  // i.e. mp_integer value 1.  Verifies the canonical denormal pattern
  // from `float_utilst::pack` / `float_bvt::pack` (J=0 for exp=0).
  const mp_integer smallest_denormal_80 = 1;

  // Positive infinity: J=1, exp=all-1s, frac=0.
  const mp_integer pos_inf_80 = from_hex("7FFF8000000000000000");

  // A representable quiet NaN: J=1, exp=all-1s, frac with at least one
  // bit set (here, the fraction MSB so the NaN is "quiet" on hardware
  // that interprets that bit as the quiet flag).
  const mp_integer quiet_nan_80 = from_hex("7FFFC000000000000000");

  for(const auto &spec :
      {ieee_float_spect::x86_80(),
       ieee_float_spect::x86_96(),
       ieee_float_spect::x86_128()})
  {
    auto make = [&spec](mp_integer i) -> ieee_floatt
    {
      ieee_floatt v{spec, ieee_floatt::ROUND_TO_EVEN};
      v.from_integer(i);
      return v;
    };

    // Round-trip of the reference encodings of representable values.
    {
      const auto v = make(1);
      REQUIRE(v.pack() == one_80);

      ieee_float_valuet u{spec};
      u.unpack(one_80);
      REQUIRE(u == v);
    }

    {
      const auto v = make(-1);
      REQUIRE(v.pack() == neg_one_80);

      ieee_float_valuet u{spec};
      u.unpack(neg_one_80);
      REQUIRE(u == v);
    }

    {
      const auto v = make(2);
      REQUIRE(v.pack() == two_80);

      ieee_float_valuet u{spec};
      u.unpack(two_80);
      REQUIRE(u == v);
    }

    {
      const auto v = make(0);
      REQUIRE(v.pack() == zero_80);

      ieee_float_valuet u{spec};
      u.unpack(zero_80);
      REQUIRE(u == v);
    }

    {
      ieee_floatt v{spec, ieee_floatt::ROUND_TO_EVEN};
      v.build(1, -1);
      REQUIRE(v.pack() == half_80);

      ieee_float_valuet u{spec};
      u.unpack(half_80);
      REQUIRE(u == v);
    }

    // Round-trip a range of integers through pack/unpack.
    for(int i : {-1024, -3, -2, -1, 0, 1, 2, 3, 7, 1024})
    {
      const auto v = make(i);
      ieee_float_valuet u{spec};
      u.unpack(v.pack());
      REQUIRE(u == v);
    }

    // Non-integer encodings: NaN, infinity, smallest denormal.  These
    // exercise the special-case branches in `unpack`/`pack` that are
    // not reached by the integer round-trip above.

    // Positive infinity: unpack -> classify as infinity -> pack
    // re-emits the same canonical pattern.
    {
      ieee_float_valuet u{spec};
      u.unpack(pos_inf_80);
      REQUIRE(u.is_infinity());
      REQUIRE(!u.get_sign());
      REQUIRE(u.pack() == pos_inf_80);
    }

    // A quiet NaN.  Pack re-emits a canonical NaN pattern, which is
    // not necessarily bitwise equal to the input (the exact NaN
    // payload is implementation-defined), so we only check that the
    // round-trip preserves the NaN classification.
    {
      ieee_float_valuet u{spec};
      u.unpack(quiet_nan_80);
      REQUIRE(u.is_NaN());

      ieee_float_valuet u2{spec};
      u2.unpack(u.pack());
      REQUIRE(u2.is_NaN());
    }

    // Smallest positive denormal: J=0, exp=0, frac=1.  An x86 denormal
    // must be encoded with J=0, and `unpack` of J=0+exp=0 must use the
    // denormal exponent 1-bias.
    {
      ieee_float_valuet u{spec};
      u.unpack(smallest_denormal_80);
      REQUIRE(u.pack() == smallest_denormal_80);
    }

    // Pseudo-NaN, pseudo-infinity, and unnormals (J=0 with a non-zero
    // exponent) are invalid operands for x87 hardware and are NaN.
    for(const char *hex :
        {"7FFF0000000000000001",  // pseudo-NaN
         "7FFF0000000000000000",  // pseudo-infinity
         "3FFF0000000000000001",  // unnormal
         "40000000000000000000"}) // unnormal with a zero fraction
    {
      ieee_float_valuet u{spec};
      u.unpack(from_hex(hex));
      REQUIRE(u.is_NaN());
    }

    // A pseudo-denormal (exp=0, J=1) has the value 2^(1-bias) * 1.fraction,
    // i.e., the same value as the encoding with exp=1, which is the
    // canonical encoding that pack produces.
    {
      ieee_float_valuet pseudo_denormal{spec};
      pseudo_denormal.unpack(power(2, 63));
      ieee_float_valuet smallest_normal{spec};
      smallest_normal.unpack(power(2, 64) + power(2, 63));
      REQUIRE(pseudo_denormal == smallest_normal);
      REQUIRE(pseudo_denormal.is_normal());
      REQUIRE(pseudo_denormal.pack() == power(2, 64) + power(2, 63));
    }

    // Largest and smallest finite normal values.
    {
      ieee_float_valuet u{spec};
      u.make_fltmax();
      REQUIRE(u.pack() == from_hex("7FFEFFFFFFFFFFFFFFFF"));
      u.make_fltmin();
      REQUIRE(u.pack() == from_hex("00018000000000000000"));
    }

    // Stepping to the adjacent values across the boundaries of a binade
    // and of the denormal range yields canonical encodings.
    {
      ieee_floatt u{spec, ieee_floatt::ROUND_TO_EVEN};
      u.unpack(one_80);
      u.decrement();
      REQUIRE(u.pack() == from_hex("3FFEFFFFFFFFFFFFFFFF"));
      u.increment();
      REQUIRE(u.pack() == one_80);
      u.unpack(from_hex("00007FFFFFFFFFFFFFFF")); // largest denormal
      u.increment();
      REQUIRE(u.pack() == from_hex("00018000000000000000"));
      u.decrement();
      REQUIRE(u.pack() == from_hex("00007FFFFFFFFFFFFFFF"));
    }
  }
}

TEST_CASE(
  "ieee_floatt: arithmetic and change_spec on x86 80-bit extended",
  "[core][util][ieee_float][x86_extended]")
{
  // The expected results follow from the definition of the format and the
  // rounding rules, as described in the comments; they are not taken from
  // hardware.  The simplifier uses these operations for constant folding.
  auto from_hex = [](const char *hex) -> mp_integer
  { return string2integer(hex, 16); };

  const auto dp = ieee_float_spect::double_precision();
  const auto RNE = ieee_floatt::ROUND_TO_EVEN;
  const auto RTZ = ieee_floatt::ROUND_TO_ZERO;
  const auto RUP = ieee_floatt::ROUND_TO_PLUS_INF;
  const auto RDN = ieee_floatt::ROUND_TO_MINUS_INF;

  // 1 = 1.0b * 2^0, 2 = 1.0b * 2^1, 3 = 1.1b * 2^1
  const char *const one = "3FFF8000000000000000";
  const char *const two = "40008000000000000000";
  const char *const three = "4000C000000000000000";
  // 1/3 = 1.0101...b * 2^-2; the 64-bit significand is followed by the bits
  // 1010..., i.e., 2/3 of a unit in the last place, which rounds up when
  // rounding to nearest or upwards.
  const char *const third_up = "3FFDAAAAAAAAAAAAAAAB";
  const char *const third_down = "3FFDAAAAAAAAAAAAAAAA";
  const char *const fltmax = "7FFEFFFFFFFFFFFFFFFF";
  const char *const fltmin = "00018000000000000000";
  const char *const plus_inf = "7FFF8000000000000000";
  const char *const NaN = "7FFFC000000000000000";

  for(const auto &spec :
      {ieee_float_spect::x86_80(),
       ieee_float_spect::x86_96(),
       ieee_float_spect::x86_128()})
  {
    INFO("width " << spec.width());
    // all padding bits set; the padding is not part of the value
    const mp_integer padding =
      power(2, spec.width()) - power(2, spec.value_width());

    auto make = [&](const char *hex, ieee_floatt::rounding_modet rm)
    {
      ieee_floatt result{spec, rm};
      result.unpack(from_hex(hex) + padding);
      return result;
    };
    // a constant expression whose padding is set
    auto make_expr = [&](const char *hex)
    {
      return constant_exprt{
        integer2bvrep(from_hex(hex) + padding, spec.width()), spec.to_type()};
    };

    auto plus =
      [&](const char *a, const char *b, ieee_floatt::rounding_modet rm)
    {
      ieee_floatt result = make(a, rm);
      result += make(b, rm);
      return result.pack();
    };
    auto minus =
      [&](const char *a, const char *b, ieee_floatt::rounding_modet rm)
    {
      ieee_floatt result = make(a, rm);
      result -= make(b, rm);
      return result.pack();
    };
    auto mult =
      [&](const char *a, const char *b, ieee_floatt::rounding_modet rm)
    {
      ieee_floatt result = make(a, rm);
      result *= make(b, rm);
      return result.pack();
    };
    auto div = [&](const char *a, const char *b, ieee_floatt::rounding_modet rm)
    {
      ieee_floatt result = make(a, rm);
      result /= make(b, rm);
      return result.pack();
    };

    REQUIRE(plus(one, two, RNE) == from_hex(three));
    REQUIRE(minus(one, one, RNE) == 0);
    REQUIRE(div(one, three, RNE) == from_hex(third_up));
    REQUIRE(div(one, three, RUP) == from_hex(third_up));
    REQUIRE(div(one, three, RTZ) == from_hex(third_down));
    REQUIRE(div(one, three, RDN) == from_hex(third_down));
    // 2^-64 is half a unit in the last place of 1: a tie, which rounds to
    // the even significand when rounding to nearest
    {
      ieee_floatt epsilon{spec, RNE};
      epsilon.build(1, -64);
      ieee_floatt sum = make(one, RNE);
      sum += epsilon;
      REQUIRE(sum.pack() == from_hex(one));

      ieee_floatt epsilon_up{spec, RUP};
      epsilon_up.build(1, -64);
      ieee_floatt sum_up = make(one, RUP);
      sum_up += epsilon_up;
      REQUIRE(sum_up.pack() == from_hex("3FFF8000000000000001"));
    }
    // 2^-16382 / 2 = 2^-16383 is a denormal: J-bit clear, exponent 0
    REQUIRE(div(fltmin, two, RNE) == from_hex("00004000000000000000"));
    // overflow
    REQUIRE(mult(fltmax, two, RNE) == from_hex(plus_inf));
    REQUIRE(mult(fltmax, two, RTZ) == from_hex(fltmax));
    // -1 * 0 = -0
    REQUIRE(
      mult("BFFF8000000000000000", "00000000000000000000", RNE) ==
      from_hex("80000000000000000000"));
    // 0 / 0 is NaN
    REQUIRE(
      div("00000000000000000000", "00000000000000000000", RNE) ==
      from_hex(NaN));

    // change_spec, from x86 extended to double: 1/3 rounds to the double
    // nearest to 1/3, the largest finite value overflows, and the smallest
    // denormal underflows to zero, or to the smallest double denormal when
    // rounding upwards
    {
      ieee_floatt v = make(third_up, RNE);
      v.change_spec(dp);
      REQUIRE(v.pack() == from_hex("3FD5555555555555"));

      v = make(fltmax, RNE);
      v.change_spec(dp);
      REQUIRE(v.pack() == from_hex("7FF0000000000000"));

      v = make("00000000000000000001", RNE);
      v.change_spec(dp);
      REQUIRE(v.pack() == 0);

      v = make("00000000000000000001", RUP);
      v.change_spec(dp);
      REQUIRE(v.pack() == 1);
    }

    // change_spec, from double to x86 extended: the 53-bit significand is
    // padded with zeros, and a double denormal becomes normal
    {
      ieee_floatt v{dp, RNE};
      v.unpack(from_hex("3FB999999999999A")); // 0.1
      v.change_spec(spec);
      REQUIRE(v.pack() == from_hex("3FFBCCCCCCCCCCCCD000"));

      v = ieee_floatt{dp, RNE};
      v.unpack(1); // 2^-1074
      v.change_spec(spec);
      REQUIRE(v.pack() == from_hex("3BCD8000000000000000"));
    }

    // from_expr ignores the padding, and to_expr writes zeros to it
    {
      const ieee_float_valuet v{make_expr(one)};
      REQUIRE(v == ieee_floatt::one(spec));
      REQUIRE(
        bvrep2integer(v.to_expr().get_value(), spec.width(), false) ==
        from_hex(one));
    }

    // constant folding in the simplifier
    {
      symbol_tablet symbol_table;
      const namespacet ns{symbol_table};
      const exprt sum = simplify_expr(
        ieee_float_op_exprt{
          make_expr(one),
          ID_floatbv_plus,
          make_expr(two),
          ieee_floatt::rounding_mode_expr(RNE)},
        ns);
      REQUIRE(sum.is_constant());
      REQUIRE(
        bvrep2integer(to_constant_expr(sum).get_value(), spec.width(), false) ==
        from_hex(three));

      for(const auto &dest_spec :
          {ieee_float_spect::x86_80(),
           ieee_float_spect::x86_96(),
           ieee_float_spect::x86_128()})
      {
        if(dest_spec == spec)
          continue;
        const exprt converted = simplify_expr(
          floatbv_typecast_exprt{
            make_expr(third_up),
            ieee_floatt::rounding_mode_expr(RNE),
            dest_spec.to_type()},
          ns);
        REQUIRE(converted.is_constant());
        REQUIRE(
          bvrep2integer(
            to_constant_expr(converted).get_value(),
            dest_spec.width(),
            false) == from_hex(third_up));
      }
    }
  }
}
