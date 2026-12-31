/*******************************************************************\

Module: Unit tests for util/ieee_float

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/config.h>
#include <util/ieee_float.h>

#include <testing-utils/use_catch.h>

#include <cstdint>
#include <limits>
#include <vector>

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

TEST_CASE("ieee_float_valuet NaN encodings", "[core][util][ieee_float]")
{
  const auto sp = ieee_float_spect::single_precision();

  auto unpacked = [&sp](const mp_integer &bits) -> ieee_float_valuet
  {
    ieee_float_valuet v{sp};
    v.unpack(bits);
    return v;
  };

  SECTION("unpack and pack keep the sign and the payload")
  {
    for(const mp_integer &bits :
        {mp_integer{0x7FC00000},
         mp_integer{0x7FC00001},
         mp_integer{0xFFC00001},
         mp_integer{0x7F800001},
         mp_integer{0xFFBFFFFF}})
    {
      const auto v = unpacked(bits);
      REQUIRE(v.is_NaN());
      REQUIRE(v.pack() == bits);
    }
  }

  SECTION("set_sign only changes the sign bit")
  {
    auto v = unpacked(0xFFC00001);
    v.set_sign(false);
    REQUIRE(v.pack() == 0x7FC00001);
    v.negate();
    REQUIRE(v.pack() == 0xFFC00001);
  }

  SECTION("the default NaN is positive and quiet")
  {
    REQUIRE(ieee_float_valuet::NaN(sp).pack() == 0x7FC00000);
    REQUIRE(
      ieee_float_valuet::NaN(ieee_float_spect::double_precision()).pack() ==
      mp_integer{0x7FF8000000000000});
  }

  SECTION("arithmetic yields the default NaN or propagates the payload")
  {
    const auto saved = config.ansi_c;
    config.ansi_c.NaN_operand_propagates = true;
    config.ansi_c.default_NaN_pattern = 0b01000000;

    ieee_floatt zero{sp, ieee_floatt::rounding_modet::ROUND_TO_EVEN};
    zero.make_zero();
    ieee_floatt quotient = zero;
    quotient /= zero;
    REQUIRE(quotient.pack() == 0x7FC00000);

    ieee_floatt one{sp, ieee_floatt::rounding_modet::ROUND_TO_EVEN};
    one.from_integer(1);
    ieee_floatt sum{sp, ieee_floatt::rounding_modet::ROUND_TO_EVEN};
    sum.unpack(0x7FC00001);
    sum += one;
    REQUIRE(sum.pack() == 0x7FC00001);

    config.ansi_c.NaN_operand_propagates = false;
    sum.unpack(0x7FC00001);
    sum += one;
    REQUIRE(sum.pack() == 0x7FC00000);

    config.ansi_c = saved;
  }

  SECTION("packed equality distinguishes NaN encodings")
  {
    REQUIRE(unpacked(0x7FC00001) == unpacked(0x7FC00001));
    REQUIRE_FALSE(unpacked(0x7FC00001) == unpacked(0xFFC00001));
    REQUIRE_FALSE(unpacked(0x7FC00001) == unpacked(0x7FC00002));
    REQUIRE_FALSE(unpacked(0x7FC00001).ieee_equal(unpacked(0x7FC00001)));
  }
}

TEST_CASE("Sign and payload of NaN results", "[core][util][ieee_float]")
{
  const auto sp = ieee_float_spect::single_precision();
  const auto rm = ieee_floatt::rounding_modet::ROUND_TO_EVEN;

  auto value = [&sp, &rm](const mp_integer &bits)
  {
    ieee_floatt v{sp, rm};
    v.unpack(bits);
    return v;
  };
  const ieee_floatt negative_NaN = value(0xFFC00001);
  const ieee_floatt positive_NaN = value(0x7FC00002);
  const ieee_floatt zero = value(0);
  const ieee_floatt one = value(0x3F800000);
  const ieee_floatt inf = value(0x7F800000);

  // the packed results of n + 1, 1 - n, n * 1, 1 / n, (double)n,
  // round_to_integral(n), n + p, p + n, 0 / 0, inf - inf, 0 * inf
  auto results = [&]()
  {
    std::vector<mp_integer> r;
    auto binary = [&r](ieee_floatt a, const ieee_floatt &b, char op)
    {
      switch(op)
      {
      case '+':
        a += b;
        break;
      case '-':
        a -= b;
        break;
      case '*':
        a *= b;
        break;
      case '/':
        a /= b;
        break;
      }
      r.push_back(a.pack());
    };
    binary(negative_NaN, one, '+');
    binary(one, negative_NaN, '-');
    binary(negative_NaN, one, '*');
    binary(one, negative_NaN, '/');
    ieee_floatt converted = negative_NaN;
    converted.change_spec(ieee_float_spect::single_precision());
    r.push_back(converted.pack());
    r.push_back(negative_NaN.round_to_integral().pack());
    binary(negative_NaN, positive_NaN, '+');
    binary(positive_NaN, negative_NaN, '+');
    binary(zero, zero, '/');
    binary(inf, inf, '-');
    binary(zero, inf, '*');
    return r;
  };

  const auto saved = config.ansi_c;
  // the default NaN with either sign, and the NaN operands
  const mp_integer pos = 0x7FC00000, neg = 0xFFC00000;
  const mp_integer n = 0xFFC00001, p = 0x7FC00002;

  SECTION("x86: a NaN operand propagates, the default NaN is negative")
  {
    config.ansi_c.NaN_operand_propagates = true;
    config.ansi_c.default_NaN_pattern = 0b11000000;
    REQUIRE(
      results() ==
      std::vector<mp_integer>{n, n, n, n, n, n, n, p, neg, neg, neg});
  }

  SECTION("Arm: a NaN operand propagates, the default NaN is positive")
  {
    config.ansi_c.NaN_operand_propagates = true;
    config.ansi_c.default_NaN_pattern = 0b01000000;
    REQUIRE(
      results() ==
      std::vector<mp_integer>{n, n, n, n, n, n, n, p, pos, pos, pos});
  }

  SECTION("RISC-V: every NaN result is the default NaN")
  {
    config.ansi_c.NaN_operand_propagates = false;
    config.ansi_c.default_NaN_pattern = 0b01000000;
    REQUIRE(
      results() == std::vector<mp_integer>{
                     pos, pos, pos, pos, pos, pos, pos, pos, pos, pos, pos});
  }

  SECTION("invalid products and quotients with the sign of a product")
  {
    config.ansi_c.NaN_operand_propagates = true;
    config.ansi_c.default_NaN_pattern = 0b01000000;
    config.ansi_c.invalid_product_NaN_has_product_sign = true;
    // with positive zeros and infinities, as on Arm
    REQUIRE(
      results() ==
      std::vector<mp_integer>{n, n, n, n, n, n, n, p, pos, pos, pos});

    const ieee_floatt minus_zero = value(0x80000000);
    const ieee_floatt minus_inf = value(0xFF800000);
    auto product = [](ieee_floatt a, const ieee_floatt &b)
    {
      a *= b;
      return a.pack();
    };
    auto quotient = [](ieee_floatt a, const ieee_floatt &b)
    {
      a /= b;
      return a.pack();
    };
    auto sum = [](ieee_floatt a, const ieee_floatt &b)
    {
      a += b;
      return a.pack();
    };
    REQUIRE(product(minus_zero, inf) == neg);
    REQUIRE(product(zero, minus_inf) == neg);
    REQUIRE(product(minus_inf, minus_zero) == pos);
    REQUIRE(quotient(minus_zero, zero) == neg);
    REQUIRE(quotient(zero, minus_zero) == neg);
    REQUIRE(quotient(minus_zero, minus_zero) == pos);
    REQUIRE(quotient(minus_inf, inf) == neg);
    // NaN operands propagate with their signs and payloads
    REQUIRE(product(negative_NaN, value(0xC0000000)) == n);
    // sums are not affected
    REQUIRE(sum(minus_inf, inf) == pos);
  }

  config.ansi_c = saved;
}

TEST_CASE("Payload of propagated NaN operands", "[core][util][ieee_float]")
{
  const auto sp = ieee_float_spect::single_precision();
  const auto dp = ieee_float_spect::double_precision();
  const auto rm = ieee_floatt::rounding_modet::ROUND_TO_EVEN;

  auto value = [&rm](const ieee_float_spect &spec, const mp_integer &bits)
  {
    ieee_floatt v{spec, rm};
    v.unpack(bits);
    return v;
  };
  auto converted = [](ieee_floatt v, const ieee_float_spect &spec)
  {
    v.change_spec(spec);
    return v.pack();
  };

  const auto saved = config.ansi_c;
  config.ansi_c.NaN_operand_propagates = true;
  config.ansi_c.default_NaN_pattern = 0b01000000;
  config.ansi_c.NaN_2_operand_rule = configt::ansi_ct::NaN_2_operand_rulet::AB;

  SECTION("a signalling NaN is quieted, the payload is kept")
  {
    ieee_floatt r = value(sp, 0x7F800003);
    r += value(sp, 0x3F800000);
    REQUIRE(r.pack() == 0x7FC00003);
    REQUIRE(value(sp, 0xFF800001).round_to_integral().pack() == 0xFFC00001);
  }

  SECTION("widening appends zeros to the fraction")
  {
    REQUIRE(converted(value(sp, 0xFFC00001), dp) == 0xFFF8000020000000);
    REQUIRE(converted(value(sp, 0x7F800003), dp) == 0x7FF8000060000000);
  }

  SECTION("narrowing keeps the most significant bits of the fraction")
  {
    REQUIRE(converted(value(dp, 0x7FF8000000000001), sp) == 0x7FC00000);
    REQUIRE(converted(value(dp, 0x7FF0000000000001), sp) == 0x7FC00000);
    REQUIRE(converted(value(dp, 0xFFFFFFFFE0000000), sp) == 0xFFFFFFFF);
  }

  SECTION("without propagation, the result is the default NaN")
  {
    config.ansi_c.NaN_operand_propagates = false;
    REQUIRE(converted(value(sp, 0xFFC00001), dp) == 0x7FF8000000000000);
    REQUIRE(value(sp, 0xFF800001).round_to_integral().pack() == 0x7FC00000);
  }

  config.ansi_c = saved;
}

TEST_CASE("NaN encodings by architecture", "[core][util][ieee_float]")
{
  const auto hp = ieee_float_spect::half_precision();
  const auto sp = ieee_float_spect::single_precision();
  const auto dp = ieee_float_spect::double_precision();
  const auto qp = ieee_float_spect::quadruple_precision();
  const auto rm = ieee_floatt::rounding_modet::ROUND_TO_EVEN;

  auto value = [&rm](const ieee_float_spect &spec, const mp_integer &bits)
  {
    ieee_floatt v{spec, rm};
    v.unpack(bits);
    return v;
  };

  const auto saved = config.ansi_c;
  config.ansi_c.NaN_sign_is_nondet = false;

  SECTION("the default NaN follows QEMU's default_nan_pattern")
  {
    struct expectedt
    {
      std::uint8_t pattern;
      mp_integer half, single, double_, quad_high;
    };
    const std::vector<expectedt> expected{
      // x86
      {0b11000000, 0xFE00, 0xFFC00000, 0xFFF8000000000000, 0xFFFF8000},
      // Arm, RISC-V and most others
      {0b01000000, 0x7E00, 0x7FC00000, 0x7FF8000000000000, 0x7FFF8000},
      // SPARC
      {0b01111111, 0x7FFF, 0x7FFFFFFF, 0x7FFFFFFFFFFFFFFF, 0x7FFFFFFF},
      // legacy MIPS and SH-4
      {0b00111111, 0x7DFF, 0x7FBFFFFF, 0x7FF7FFFFFFFFFFFF, 0x7FFF7FFF},
      // HPPA
      {0b00100000, 0x7D00, 0x7FA00000, 0x7FF4000000000000, 0x7FFF4000}};
    for(const auto &e : expected)
    {
      config.ansi_c.default_NaN_pattern = e.pattern;
      INFO(static_cast<unsigned>(e.pattern));
      REQUIRE(ieee_float_valuet::default_NaN(hp).pack() == e.half);
      REQUIRE(ieee_float_valuet::default_NaN(sp).pack() == e.single);
      REQUIRE(ieee_float_valuet::default_NaN(dp).pack() == e.double_);
      REQUIRE(
        ieee_float_valuet::default_NaN(qp).pack() / power(2, 96) ==
        e.quad_high);
      ieee_floatt zero{sp, rm};
      zero.make_zero();
      zero /= zero;
      REQUIRE(zero.pack() == e.single);
      // with two and with one fraction bit, the default NaN is a NaN
      REQUIRE(ieee_float_valuet::default_NaN({2, 5}).is_NaN());
      REQUIRE(ieee_float_valuet::default_NaN({1, 5}).is_NaN());
    }
    config.ansi_c.default_NaN_pattern = 0b00100000;
    REQUIRE(ieee_float_valuet::default_NaN({2, 5}).pack() == 0b01111101);
    REQUIRE(ieee_float_valuet::default_NaN({1, 5}).pack() == 0b0111111);
  }

  SECTION("HPPA: a NaN is signalling if the most significant bit is set")
  {
    config.ansi_c.NaN_operand_propagates = true;
    config.ansi_c.default_NaN_pattern = 0b00100000;
    config.ansi_c.signalling_NaN_bit_is_one = true;
    config.ansi_c.NaN_2_operand_rule =
      configt::ansi_ct::NaN_2_operand_rulet::S_AB;
    const ieee_floatt one = value(sp, 0x3F800000);

    auto sum = [](ieee_floatt a, const ieee_floatt &b)
    {
      a += b;
      return a.pack();
    };
    auto converted = [](ieee_floatt v, const ieee_float_spect &spec)
    {
      v.change_spec(spec);
      return v.pack();
    };

    // quieting clears the most significant bit and sets the second one
    REQUIRE(sum(value(sp, 0xFFC00001), one) == 0xFFA00001);
    REQUIRE(sum(value(sp, 0x7FC00000), one) == 0x7FA00000);
    REQUIRE(sum(value(sp, 0x7FE00000), one) == 0x7FA00000);
    // a quiet NaN is propagated unchanged
    REQUIRE(sum(value(sp, 0x7F800003), one) == 0x7F800003);
    // a signalling NaN takes precedence
    REQUIRE(sum(value(sp, 0x7F800003), value(sp, 0x7FC00002)) == 0x7FA00002);
    REQUIRE(
      converted(value(sp, 0xFFC00001), dp) == mp_integer{0xFFF4000020000000});
    REQUIRE(converted(value(dp, 0xFFFFFFFFE0000000), sp) == 0xFFBFFFFF);
    // narrowing a quiet NaN whose most significant fraction bits are zero
    // sets the second bit (PA-RISC 2.0 Architecture, 8-23)
    REQUIRE(converted(value(dp, 0x7FF0000000000001), sp) == 0x7FA00000);
    // inf + -inf is the default NaN
    REQUIRE(sum(value(sp, 0x7F800000), value(sp, 0xFF800000)) == 0x7FA00000);
  }

  SECTION("GCC's quieting and default NaN with HPPA's encoding")
  {
    // mips_single_format and mips_double_format in gcc/real.cc
    config.ansi_c.NaN_operand_propagates = true;
    config.ansi_c.default_NaN_pattern = 0b00111111;
    config.ansi_c.signalling_NaN_bit_is_one = true;
    config.ansi_c.quieting_sets_second_NaN_bit = false;
    config.ansi_c.default_NaN_widens_to_default_NaN = true;
    config.ansi_c.NaN_2_operand_rule =
      configt::ansi_ct::NaN_2_operand_rulet::AB;
    const ieee_floatt one = value(sp, 0x3F800000);

    auto sum = [](ieee_floatt a, const ieee_floatt &b)
    {
      a += b;
      return a.pack();
    };
    auto converted = [](ieee_floatt v, const ieee_float_spect &spec)
    {
      v.change_spec(spec);
      return v.pack();
    };

    // quieting clears the most significant bit, and sets the second one
    // only if no other bit is set
    REQUIRE(sum(value(sp, 0xFFC00001), one) == 0xFF800001);
    REQUIRE(sum(value(sp, 0x7FC00000), one) == 0x7FA00000);
    REQUIRE(sum(value(sp, 0x7FFFFFFF), one) == 0x7FBFFFFF);
    // a quiet NaN is propagated unchanged
    REQUIRE(sum(value(sp, 0x7F800003), one) == 0x7F800003);
    // the default NaN, in a wider format, is the default NaN
    REQUIRE(
      converted(value(sp, 0x7FBFFFFF), dp) == mp_integer{0x7FF7FFFFFFFFFFFF});
    REQUIRE(
      converted(value(sp, 0xFFFFFFFF), dp) == mp_integer{0xFFF7FFFFFFFFFFFF});
    // other NaNs get zeros appended
    REQUIRE(
      converted(value(sp, 0x7FBFFFFE), dp) == mp_integer{0x7FF7FFFFC0000000});
    REQUIRE(
      converted(value(sp, 0x7FC00005), dp) == mp_integer{0x7FF00000A0000000});
    // narrowing keeps the most significant bits
    REQUIRE(converted(value(dp, 0x7FF7FFFFFFFFFFFF), sp) == 0x7FBFFFFF);
    REQUIRE(converted(value(dp, 0x7FF0000000000005), sp) == 0x7FA00000);
    // invalid operations give the default NaN
    REQUIRE(sum(value(sp, 0x7F800000), value(sp, 0xFF800000)) == 0x7FBFFFFF);
  }

  config.ansi_c = saved;
}
