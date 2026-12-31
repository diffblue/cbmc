/*******************************************************************\

Module: Unit tests for float utils and approximation

Author: Daniel Kroening

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/config.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/floatbv/float_approximation.h>
#include <solvers/floatbv/float_bv.h>
#include <solvers/floatbv/float_utils.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

#include <cstdint>
#include <iostream>
#include <limits>
#include <optional>
#include <random>
#include <string>
#include <utility>
#include <vector>

typedef std::uniform_int_distribution<unsigned> distt;

static float random_float(distt &dist, std::mt19937 &gen)
{
  union
  {
    float f;
    unsigned int i;
  } u;

  u.i = dist(gen);
  u.i = (u.i << 16) ^ dist(gen);

  return u.f;
}

static bool eq(const ieee_float_valuet &a, const ieee_float_valuet &b)
{
  return (a.is_NaN() && b.is_NaN()) ||
         (a.is_infinity() && b.is_infinity() && a.get_sign() == b.get_sign()) ||
         a == b;
}

#if 0
static std::string to_str(const bvt &bv)
{
  std::string result;
  for(unsigned i=0; i<bv.size(); i++)
  {
    char ch;
    if(bv[i]==const_literal(true))
      ch='1';
    else if(bv[i]==const_literal(false))
      ch='0';
    else
      ch='?';
    result=ch+result;
  }
  return result;
}
#endif

typedef enum { PLUS=0, MINUS=1, MULT=2, DIV=3 } binopt;
const char *binopsyms[]={ " + ", " - ", " * ", " / " };

static float set_values(
  distt &dist,
  std::mt19937 &gen,
  float_utilst &float_utils,
  float &f1,
  float &f2,
  ieee_float_valuet &i1,
  ieee_float_valuet &i2)
{
  f1 = random_float(dist, gen);
  f2 = random_float(dist, gen);
  i1.from_float(f1);
  i2.from_float(f2);
  float_utils.spec = i1.spec;

  return f1;
}

static bvt compute(
  unsigned i,
  float_utilst &float_utils,
  const float &f2,
  float &f3,
  const ieee_float_valuet &i1,
  const ieee_float_valuet &i2)
{
  const bvt b1 = float_utils.build_constant(i1);
  const bvt b2 = float_utils.build_constant(i2);

  const auto op = i % 4;

  switch(op)
  {
  case PLUS:
    f3 += f2;
    return float_utils.add(b1, b2);

  case MINUS:
    f3 -= f2;
    return float_utils.sub(b1, b2);

  case MULT:
    f3 *= f2;
    return float_utils.mul(b1, b2);

  case DIV:
    f3 /= f2;
    return float_utils.div(b1, b2);
  }

  return bvt();
}

static void print(
  unsigned i,
  const ieee_float_valuet &i1,
  const ieee_float_valuet &i2,
  const ieee_float_valuet &i3,
  const ieee_float_valuet &fres,
  const float &f1,
  const float &f2,
  const float &f3)
{
  const unsigned op = i % 4;
  const char *opsym = binopsyms[op];

  std::cout << i1 << opsym << i2 << " != " << fres << '\n';
  std::cout << f1 << opsym << f2 << " == " << f3 << '\n';
  std::cout << integer2binary(i1.get_exponent(), i1.spec.e) << " "
            << integer2binary(i1.get_fraction(), i1.spec.f + 1) << opsym
            << integer2binary(i2.get_exponent(), i1.spec.e) << " "
            << integer2binary(i2.get_fraction(), i1.spec.f + 1) << " != "
            << integer2binary(fres.get_exponent(), i1.spec.e) << " "
            << integer2binary(fres.get_fraction(), i1.spec.f + 1) << '\n';
  std::cout << integer2binary(i1.get_exponent(), i1.spec.e) << " "
            << integer2binary(i1.get_fraction(), i1.spec.f + 1) << opsym
            << integer2binary(i2.get_exponent(), i1.spec.e) << " "
            << integer2binary(i2.get_fraction(), i1.spec.f + 1) << " == "
            << integer2binary(i3.get_exponent(), i1.spec.e) << " "
            << integer2binary(i3.get_fraction(), i1.spec.f + 1) << '\n';
}

SCENARIO("float_utils", "[core][solvers][floatbv][float_utils]")
{
  ieee_float_valuet i1, i2, i3;
  float f1, f2, f3;

  std::random_device rd;
  std::mt19937 gen(rd());
  distt dist(0, std::numeric_limits<unsigned>::max());

  for(unsigned i = 0; i < 200; i++)
  {
    satcheckt satcheck(null_message_handler);
    float_utilst float_utils(satcheck);

    GIVEN("Two random floating point numbers")
    {
      f3 = set_values(dist, gen, float_utils, f1, f2, i1, i2);
      bvt res = compute(i, float_utils, f2, f3, i1, i2);

      THEN("Machine execution yields the same result as symbolic computation")
      {
        i3.from_float(f3);

        const satcheckt::resultt result = satcheck.prop_solve();
        REQUIRE(result == satcheckt::resultt::P_SATISFIABLE);

        const ieee_float_valuet fres = float_utils.get(res);

        if(!eq(fres, i3))
          print(i, i1, i2, i3, fres, f1, f2, f3);

        REQUIRE(eq(fres, i3));
      }
    }
  }
}

SCENARIO("float_approximation", "[core][solvers][floatbv][float_approximation]")
{
  ieee_float_valuet i1, i2, i3;
  float f1, f2, f3;

  std::random_device rd;
  std::mt19937 gen(rd());
  distt dist(0, std::numeric_limits<unsigned>::max());

  for(unsigned i = 0; i < 200; i++)
  {
    satcheckt satcheck(null_message_handler);
    float_approximationt float_utils(satcheck);

    GIVEN("Two random floating point numbers")
    {
      f3 = set_values(dist, gen, float_utils, f1, f2, i1, i2);
      bvt res = compute(i, float_utils, f2, f3, i1, i2);

      THEN("Machine execution yields the same result as symbolic computation")
      {
        i3.from_float(f3);

        const satcheckt::resultt result = satcheck.prop_solve();
        REQUIRE(result == satcheckt::resultt::P_SATISFIABLE);

        const ieee_float_valuet fres = float_utils.get(res);

        if(!eq(fres, i3))
          print(i, i1, i2, i3, fres, f1, f2, f3);

        REQUIRE(eq(fres, i3));
      }
    }
  }
}

static ieee_float_valuet
round_to_integral(ieee_float_valuet op, ieee_floatt::rounding_modet rm)
{
  satcheckt satcheck(null_message_handler);
  float_utilst float_utils(satcheck);
  float_utils.rounding_mode_bits.set(rm);
  float_utils.spec = op.spec;

  // add constraint
  auto op_bv = float_utils.build_constant(op);
  bvt result_bv = float_utils.round_to_integral(op_bv);

  // solve
  const auto result = satcheck.prop_solve();
  REQUIRE(result == satcheckt::resultt::P_SATISFIABLE);

  return float_utils.get(result_bv);
}

SCENARIO(
  "float_utils_round_to_integral",
  "[core][solvers][floatbv][float_utils][round_to_integral]")
{
  const auto dp = ieee_float_spect::double_precision();

  const auto NaN = ieee_float_valuet::NaN(dp);
  const auto plus_inf = ieee_float_valuet::plus_infinity(dp);
  const auto minus_inf = ieee_float_valuet::minus_infinity(dp);
  const auto dmax = std::numeric_limits<double>::max();

  auto from_double = [](double d) -> ieee_float_valuet
  {
    ieee_float_valuet v;
    v.from_double(d);
    return v;
  };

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

SCENARIO("float_utils_fma", "[core][solvers][floatbv][float_utils]")
{
  // Test fused multiply-add: round(a * b + c) with single rounding.
  // The key property: the product a*b is computed exactly before adding c.

  satcheckt satcheck(null_message_handler);
  float_utilst float_utils(satcheck);
  float_utils.spec = ieee_float_spect::single_precision();
  auto rm = bv_utilst(satcheck).build_constant(ieee_floatt::ROUND_TO_EVEN, 32);
  float_utils.set_rounding_mode(rm);

  auto from_float = [](float f)
  {
    ieee_float_valuet v{ieee_float_spect::single_precision()};
    v.from_float(f);
    return v;
  };

  auto check_fma = [&](float a, float b, float c, float expected)
  {
    const bvt ba = float_utils.build_constant(from_float(a));
    const bvt bb = float_utils.build_constant(from_float(b));
    const bvt bc = float_utils.build_constant(from_float(c));
    const bvt result = float_utils.fma(ba, bb, bc);

    const satcheckt::resultt sat_result = satcheck.prop_solve();
    REQUIRE(sat_result == satcheckt::resultt::P_SATISFIABLE);

    const ieee_float_valuet fres = float_utils.get(result);
    const ieee_float_valuet fexp = from_float(expected);

    if(!eq(fres, fexp))
    {
      std::cout << "fma(" << a << ", " << b << ", " << c << ") = " << fres
                << " (expected " << fexp << ")\n";
    }
    REQUIRE(eq(fres, fexp));
  };

  GIVEN("Basic FMA operations")
  {
    THEN("Simple cases are correct")
    {
      check_fma(2.0f, 3.0f, 4.0f, 10.0f);
      check_fma(-3.0f, 2.0f, 10.0f, 4.0f);
      check_fma(0.0f, 100.0f, 5.0f, 5.0f);
      check_fma(1.0f, 1.0f, -1.0f, 0.0f);
    }
  }

  GIVEN("FMA differs from mul+add due to single rounding")
  {
    THEN("FMA preserves precision lost by separate mul+add")
    {
      // 0x1.fffffep+23 * 0x1.000002p+0 + 1.0:
      // mul rounds product, losing low bit -> 0x1p+24
      // FMA keeps exact product -> 0x1.000002p+24
      check_fma(0x1.fffffep+23f, 0x1.000002p+0f, 1.0f, 0x1.000002p+24f);
    }
  }

  GIVEN("FMA for remainder computation")
  {
    THEN("fma(-n, y, x) is more precise than x - n*y")
    {
      // x = 0x1.d55556p+0, y = 0x1.555556p-2, n = 5
      // x - 5*y with separate ops: 0x1.55555p-3 (two roundings)
      // fma(-5, y, x): 0x1.555554p-3 (single rounding, more precise)
      check_fma(-5.0f, 0x1.555556p-2f, 0x1.d55556p+0f, 0x1.555554p-3f);
    }
  }
}

TEST_CASE("float_utils build_constant", "[core][solvers][floatbv][float_utils]")
{
  satcheckt satcheck{null_message_handler};
  float_utilst float_utils{satcheck};
  float_utils.spec = ieee_float_spect::single_precision();

  // NaNs of either sign, quiet and signalling, with payloads, and numbers
  const std::vector<mp_integer> encodings{
    0xFFC00001,
    0x7FC00002,
    0x7F800003,
    0xFFFFFFFF,
    0x7F800000,
    0xFF800000,
    0x00000001,
    0x80000000,
    0x3F800000,
    0xC0490FDB};
  for(const auto &bits : encodings)
  {
    ieee_float_valuet value{float_utils.spec};
    value.unpack(bits);
    const bvt bv = float_utils.build_constant(value);
    REQUIRE(satcheck.prop_solve() == propt::resultt::P_SATISFIABLE);
    INFO(integer2binary(bits, 32));
    REQUIRE(float_utils.get(bv).pack() == bits);
  }
}

TEST_CASE("float_utils NaN sign", "[core][solvers][floatbv][float_utils]")
{
  const auto sp = ieee_float_spect::single_precision();
  auto value = [&sp](const mp_integer &bits)
  {
    ieee_float_valuet v{sp};
    v.unpack(bits);
    return v;
  };
  const auto negative_NaN = value(0xFFC00001);
  const auto one = value(0x3F800000);
  const auto zero = value(0);

  // whether the NaN results of n + 1, 1 - n, n * 1, n / 1, (double)n,
  // round_to_integral(n), fma(1, 1, n) and 0 / 0 can be negative, and
  // whether they can be positive
  auto possible_signs = [&](bool negative)
  {
    satcheckt satcheck(null_message_handler);
    float_utilst float_utils(satcheck);
    float_utils.spec = sp;
    const bvt rm =
      bv_utilst(satcheck).build_constant(ieee_floatt::ROUND_TO_EVEN, 32);
    float_utils.set_rounding_mode(rm);
    const bvt n = float_utils.build_constant(negative_NaN);
    const bvt o = float_utils.build_constant(one);
    const bvt z = float_utils.build_constant(zero);

    // the results are NaNs with the chosen sign
    bvt results;
    auto add_result = [&](const bvt &r)
    {
      const literalt sign = float_utilst::sign_bit(r);
      results.push_back(
        satcheck.land(float_utils.is_NaN(r), negative ? sign : !sign));
      // it is an assumption of several calls of prop_solve
      satcheck.set_frozen(results.back());
    };
    add_result(float_utils.add(n, o));
    add_result(float_utils.sub(o, n));
    add_result(float_utils.mul(n, o));
    add_result(float_utils.div(n, o));
    add_result(float_utils.round_to_integral(n));
    add_result(float_utils.fma(o, o, n));
    add_result(float_utils.div(z, z));
    // this changes float_utils.spec
    add_result(float_utils.conversion(n, ieee_float_spect::double_precision()));

    std::vector<bool> possible;
    for(const literalt &r : results)
    {
      possible.push_back(
        satcheck.prop_solve({r}) == satcheckt::resultt::P_SATISFIABLE);
    }
    return possible;
  };

  const auto saved = config.ansi_c;
  const std::vector<bool> T(8, true), F(8, false);
  const std::vector<bool> operand_only{
    true, true, true, true, true, true, false, true};

  SECTION("propagating, negative default NaN (x86)")
  {
    config.ansi_c.NaN_operand_propagates = true;
    config.ansi_c.default_NaN_pattern = 0b11000000;
    REQUIRE(possible_signs(true) == T);
    REQUIRE(possible_signs(false) == F);
  }

  SECTION("propagating, positive default NaN (Arm)")
  {
    config.ansi_c.NaN_operand_propagates = true;
    config.ansi_c.default_NaN_pattern = 0b01000000;
    REQUIRE(possible_signs(true) == operand_only);
    std::vector<bool> default_only(8, false);
    default_only[6] = true;
    REQUIRE(possible_signs(false) == default_only);
  }

  SECTION("not propagating, positive default NaN (RISC-V)")
  {
    config.ansi_c.NaN_operand_propagates = false;
    config.ansi_c.default_NaN_pattern = 0b01000000;
    REQUIRE(possible_signs(true) == F);
    REQUIRE(possible_signs(false) == T);
  }

  SECTION("--nan-with-nondet-sign")
  {
    config.ansi_c.NaN_operand_propagates = true;
    config.ansi_c.default_NaN_pattern = 0b01000000;
    config.ansi_c.NaN_sign_is_nondet = true;
    REQUIRE(possible_signs(true) == T);
    REQUIRE(possible_signs(false) == T);
  }

  config.ansi_c = saved;
}

/// \return whether \p v is a signalling NaN, as QEMU's softfloat decides
///   (frac_msb_is_snan in fpu/softfloat-specialize.c.inc) with the
///   configured convention (configt::ansi_ct::signalling_NaN_bit_is_one)
static bool reference_is_signalling(const ieee_float_valuet &v)
{
  return v.is_NaN() && (v.get_fraction() >= power(2, v.spec.f - 1)) ==
                         config.ansi_c.signalling_NaN_bit_is_one;
}

/// \return \p operand, a NaN, quieted as QEMU's softfloat does
///   (parts_silence_nan_frac in fpu/softfloat-specialize.c.inc), or, without
///   configt::ansi_ct::quieting_sets_second_NaN_bit, as GCC does
///   (encode_ieee_single in gcc/real.cc), and converted to the format \p spec
///   (keeping the most significant bits of the fraction, or, with
///   configt::ansi_ct::default_NaN_widens_to_default_NaN, the default NaN
///   of a wider format for the default NaN, as GCC's real_convert keeps a
///   canonical NaN canonical); if no fraction bit remains set, the second
///   one (or the only one) is set, as PA-RISC and GCC do (QEMU would return
///   an infinity)
static mp_integer reference_quieted(
  const ieee_float_valuet &operand,
  const ieee_float_spect &spec)
{
  mp_integer fraction = operand.get_fraction();
  const mp_integer msb = power(2, operand.spec.f - 1);
  if(reference_is_signalling(operand))
  {
    if(!config.ansi_c.signalling_NaN_bit_is_one)
      fraction += msb;
    else
    {
      fraction -= msb;
      if(operand.spec.f >= 2 && config.ansi_c.quieting_sets_second_NaN_bit)
      {
        const mp_integer second = power(2, operand.spec.f - 2);
        if((fraction / second) % 2 == 0)
          fraction += second;
      }
    }
  }
  if(
    config.ansi_c.default_NaN_widens_to_default_NaN &&
    spec.f > operand.spec.f &&
    fraction == ieee_float_valuet::default_NaN(operand.spec).get_fraction())
  {
    fraction = ieee_float_valuet::default_NaN(spec).get_fraction();
  }
  else if(spec.f >= operand.spec.f)
    fraction *= power(2, spec.f - operand.spec.f);
  else
    fraction /= power(2, operand.spec.f - spec.f);
  if(fraction == 0)
    fraction = power(2, spec.f >= 2 ? spec.f - 2 : 0);
  return (operand.get_sign() ? power(2, spec.width() - 1) : mp_integer{0}) +
         spec.max_exponent() * power(2, spec.f) + fraction;
}

/// The NaN that QEMU's softfloat (pick_nan and pick_nan_muladd in
/// fpu/softfloat-parts.c.inc) returns for \p operands under \p rule, a rule
/// named as in QEMU (for example "s_ab" or "cab"), or nothing if no operand
/// is a NaN.
static std::optional<mp_integer> reference_NaN(
  const std::string &rule,
  const std::vector<ieee_float_valuet> &operands)
{
  const bool signalling_first = rule.substr(0, 2) == "s_";
  const std::string order = rule.substr(signalling_first ? 2 : 0);

  if(signalling_first)
  {
    for(const char c : order)
    {
      const auto &operand = operands[static_cast<std::size_t>(c - 'a')];
      if(reference_is_signalling(operand))
        return reference_quieted(operand, operand.spec);
    }
  }
  for(const char c : order)
  {
    const auto &operand = operands[static_cast<std::size_t>(c - 'a')];
    if(operand.is_NaN())
      return reference_quieted(operand, operand.spec);
  }
  return {};
}

/// A convention for the encoding of NaNs: the one of IEEE 754-2008 with
/// x86's default NaN, HPPA's, and GCC's for HPPA, SH-4 and legacy MIPS when
/// it evaluates constant expressions (mips_single_format in gcc/real.cc)
struct NaN_conventiont
{
  bool signalling_NaN_bit_is_one;
  std::uint8_t default_NaN_pattern;
  bool quieting_sets_second_NaN_bit;
  bool default_NaN_widens_to_default_NaN;
  /// the default NaN in single precision
  mp_integer default_NaN;
};
static const std::vector<NaN_conventiont> NaN_conventions{
  {false, 0b11000000, true, false, 0xFFC00000},
  {true, 0b00100000, true, false, 0x7FA00000},
  {true, 0b00111111, false, true, 0x7FBFFFFF}};

/// Configures \p convention in config.ansi_c.
static void set_NaN_convention(const NaN_conventiont &convention)
{
  config.ansi_c.signalling_NaN_bit_is_one =
    convention.signalling_NaN_bit_is_one;
  config.ansi_c.default_NaN_pattern = convention.default_NaN_pattern;
  config.ansi_c.quieting_sets_second_NaN_bit =
    convention.quieting_sets_second_NaN_bit;
  config.ansi_c.default_NaN_widens_to_default_NaN =
    convention.default_NaN_widens_to_default_NaN;
}

/// \return the encoding of \p v if it is a NaN, and nothing otherwise
static std::optional<mp_integer> NaN_bits(const ieee_float_valuet &v)
{
  if(v.is_NaN())
    return v.pack();
  return {};
}

/// \return the value of the expression \p expr of float_bvt, the bit-vector
///   encoding of the SMT back-ends, for constant operands
static ieee_float_valuet evaluate(const exprt &expr)
{
  satcheckt satcheck{null_message_handler};
  boolbvt boolbv{empty_namespace, satcheck, null_message_handler};
  const symbol_exprt result{"result", expr.type()};
  boolbv.set_to_true(equal_exprt{result, expr});
  REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
  const exprt value = boolbv.get(result);
  REQUIRE(value.is_constant());
  return ieee_float_valuet{to_constant_expr(value)};
}

TEST_CASE(
  "NaN results with several NaN operands",
  "[core][solvers][floatbv][float_utils]")
{
  using rule2t = configt::ansi_ct::NaN_2_operand_rulet;
  using rule3t = configt::ansi_ct::NaN_3_operand_rulet;
  using inf_zerot = configt::ansi_ct::NaN_inf_zero_rulet;

  const auto sp = ieee_float_spect::single_precision();
  const exprt rm_expr =
    from_integer(ieee_floatt::ROUND_TO_EVEN, signedbv_typet{32});
  auto value = [&sp](const mp_integer &bits)
  {
    ieee_float_valuet v{sp};
    v.unpack(bits);
    return v;
  };
  // negative and positive quiet NaNs, negative and positive signalling
  // NaNs, with different payloads, and numbers
  const ieee_float_valuet qn = value(0xFFC00001), qp = value(0x7FC00002),
                          sn = value(0xFF800003), spos = value(0x7F800004),
                          one = value(0x3F800000), zero = value(0),
                          inf = value(0x7F800000),
                          minus_zero = value(0x80000000),
                          minus_inf = value(0xFF800000);
  // with the IEEE 754-2008 encoding, qn and qp are quiet and sn and spos
  // signalling; with HPPA's, the other way round
  const std::vector<ieee_float_valuet> values{
    qn, qp, sn, spos, one, zero, inf, minus_zero, minus_inf};

  const auto saved = config.ansi_c;
  config.ansi_c.NaN_operand_propagates = true;
  config.ansi_c.NaN_sign_is_nondet = false;

  SECTION("two operands: constant folding and the propositional encoding")
  {
    const std::vector<std::pair<rule2t, std::string>> rules{
      {rule2t::AB, "ab"},
      {rule2t::BA, "ba"},
      {rule2t::S_AB, "s_ab"},
      {rule2t::S_BA, "s_ba"}};
    // each convention and rule, without and with the sign of a product for
    // the NaN of an invalid multiplication or division
    for(const auto &convention : NaN_conventions)
      for(const auto &rule : rules)
        for(const bool product_sign : {false, true})
        {
          set_NaN_convention(convention);
          config.ansi_c.NaN_2_operand_rule = rule.first;
          config.ansi_c.invalid_product_NaN_has_product_sign = product_sign;
          for(const auto &a : values)
          {
            for(const auto &b : values)
            {
              for(int op = 0; op < 4; ++op)
              {
                // constant folding
                ieee_floatt folded{a, ieee_floatt::ROUND_TO_EVEN};
                const ieee_floatt other{b, ieee_floatt::ROUND_TO_EVEN};
                if(op == 0)
                  folded += other;
                else if(op == 1)
                  folded -= other;
                else if(op == 2)
                  folded *= other;
                else
                  folded /= other;

                // the propositional encoding
                satcheckt satcheck{null_message_handler};
                float_utilst float_utils{satcheck, sp.to_type()};
                float_utils.rounding_mode_bits.set(ieee_floatt::ROUND_TO_EVEN);
                const bvt a_bv = float_utils.build_constant(a);
                const bvt b_bv = float_utils.build_constant(b);
                const bvt result_bv = op == 0   ? float_utils.add(a_bv, b_bv)
                                      : op == 1 ? float_utils.sub(a_bv, b_bv)
                                      : op == 2 ? float_utils.mul(a_bv, b_bv)
                                                : float_utils.div(a_bv, b_bv);
                REQUIRE(satcheck.prop_solve() == propt::resultt::P_SATISFIABLE);
                const ieee_float_valuet encoded = float_utils.get(result_bv);

                // the bit-vector encoding
                const float_bvt float_bv;
                const ieee_float_valuet rewritten = evaluate(
                  op <= 1 ? float_bv.add_sub(
                              op == 1, a.to_expr(), b.to_expr(), rm_expr, sp)
                  : op == 2
                    ? float_bv.mul(a.to_expr(), b.to_expr(), rm_expr, sp)
                    : float_bv.div(a.to_expr(), b.to_expr(), rm_expr, sp));

                INFO(
                  "rule " << rule.second
                          << (product_sign ? " (product sign)" : "") << ": "
                          << integer2binary(a.pack(), 32) << " op" << op << ' '
                          << integer2binary(b.pack(), 32));
                REQUIRE(NaN_bits(encoded) == NaN_bits(folded));
                REQUIRE(NaN_bits(rewritten) == NaN_bits(folded));
                const auto reference = reference_NaN(rule.second, {a, b});
                if(reference.has_value())
                  REQUIRE(NaN_bits(folded) == reference);
                else if(folded.is_NaN())
                {
                  // an invalid operation: the default NaN, with the sign of a
                  // product if that is configured
                  const mp_integer sign_bit = power(2, 31);
                  const bool product = op >= 2;
                  const mp_integer expected =
                    product && product_sign
                      ? convention.default_NaN % sign_bit +
                          (a.get_sign() != b.get_sign() ? sign_bit
                                                        : mp_integer{0})
                      : convention.default_NaN;
                  REQUIRE(folded.pack() == expected);
                }
              }
            }
          }
        }
  }

  SECTION("fused multiply-add")
  {
    const std::vector<std::pair<rule3t, std::string>> rules{
      {rule3t::ABC, "abc"},
      {rule3t::ACB, "acb"},
      {rule3t::BAC, "bac"},
      {rule3t::BCA, "bca"},
      {rule3t::CAB, "cab"},
      {rule3t::CBA, "cba"},
      {rule3t::S_ABC, "s_abc"},
      {rule3t::S_ACB, "s_acb"},
      {rule3t::S_BAC, "s_bac"},
      {rule3t::S_BCA, "s_bca"},
      {rule3t::S_CAB, "s_cab"},
      {rule3t::S_CBA, "s_cba"}};
    const std::vector<ieee_float_valuet> fma_values{qn, qp, sn, spos, one};
    const std::vector<std::pair<inf_zerot, std::string>> inf_zero_rules{
      {inf_zerot::INPUT_NAN, "input NaN"},
      {inf_zerot::DEFAULT_NAN, "default NaN"},
      {inf_zerot::DEFAULT_NAN_IF_QUIET, "default NaN if quiet"}};

    // the NaN result of fma(a, b, c) in the propositional and the
    // bit-vector encoding, which must agree (constant folding does not fold
    // fused multiply-adds)
    auto fma_NaN = [&](
                     const ieee_float_valuet &a,
                     const ieee_float_valuet &b,
                     const ieee_float_valuet &c)
    {
      satcheckt satcheck{null_message_handler};
      float_utilst float_utils{satcheck, sp.to_type()};
      float_utils.rounding_mode_bits.set(ieee_floatt::ROUND_TO_EVEN);
      const bvt result_bv = float_utils.fma(
        float_utils.build_constant(a),
        float_utils.build_constant(b),
        float_utils.build_constant(c));
      REQUIRE(satcheck.prop_solve() == propt::resultt::P_SATISFIABLE);
      const auto encoded = NaN_bits(float_utils.get(result_bv));

      const auto rewritten = NaN_bits(evaluate(
        float_bvt{}.fma(a.to_expr(), b.to_expr(), c.to_expr(), rm_expr, sp)));
      REQUIRE(encoded == rewritten);
      return encoded;
    };

    for(const auto &convention : NaN_conventions)
      for(const auto &inf_zero_rule : inf_zero_rules)
      {
        set_NaN_convention(convention);
        config.ansi_c.NaN_inf_zero_rule = inf_zero_rule.first;
        for(const auto &rule : rules)
        {
          config.ansi_c.NaN_3_operand_rule = rule.first;
          for(const auto &a : fma_values)
          {
            for(const auto &b : fma_values)
            {
              for(const auto &c : fma_values)
              {
                const auto reference = reference_NaN(rule.second, {a, b, c});
                if(!reference.has_value())
                  continue;
                INFO(
                  "rule " << rule.second << ", " << inf_zero_rule.second << ": "
                          << integer2binary(a.pack(), 32) << ' '
                          << integer2binary(b.pack(), 32) << ' '
                          << integer2binary(c.pack(), 32));
                REQUIRE(fma_NaN(a, b, c) == reference);
              }
            }
          }
        }

        // 0 * inf + c and inf * 0 + c
        for(const auto &c : {qn, qp, sn, spos})
        {
          const bool is_default_NaN =
            inf_zero_rule.first == inf_zerot::DEFAULT_NAN ||
            (inf_zero_rule.first == inf_zerot::DEFAULT_NAN_IF_QUIET &&
             !reference_is_signalling(c));
          const std::optional<mp_integer> expected =
            is_default_NaN ? convention.default_NaN : reference_quieted(c, sp);
          INFO(inf_zero_rule.second << ": " << integer2binary(c.pack(), 32));
          REQUIRE(fma_NaN(zero, inf, c) == expected);
          REQUIRE(fma_NaN(inf, zero, c) == expected);
        }
      }
  }

  config.ansi_c = saved;
}

TEST_CASE(
  "NaN results of conversions and rounding to an integral value",
  "[core][solvers][floatbv][float_utils]")
{
  const auto sp = ieee_float_spect::single_precision();
  const auto dp = ieee_float_spect::double_precision();
  const auto hp = ieee_float_spect::half_precision();
  // formats with two and with one fraction bit
  const ieee_float_spect f2{2, 5}, f1{1, 5};
  const exprt rm_expr =
    from_integer(ieee_floatt::ROUND_TO_EVEN, signedbv_typet{32});
  auto value = [](const ieee_float_spect &spec, const mp_integer &bits)
  {
    ieee_float_valuet v{spec};
    v.unpack(bits);
    return v;
  };
  // quiet and signalling NaNs with payloads in the most and least
  // significant bits
  const std::vector<ieee_float_valuet> values{
    value(sp, 0xFFC00001),
    value(sp, 0x7F800003),
    value(sp, 0x7FFFFFFF),
    value(dp, 0x7FF8000000000001),
    value(dp, 0x7FF0000000000001),
    value(dp, 0xFFFFFFFFE0000000),
    value(hp, 0x7C01),
    value(f2, 0b01111101),
    value(f2, 0b11111110),
    value(f1, 0b0111111),
    // the default NaNs of the pattern 0b00111111
    value(sp, 0x7FBFFFFF),
    value(hp, 0x7DFF)};

  const auto saved = config.ansi_c;
  config.ansi_c.NaN_sign_is_nondet = false;

  for(const auto &convention : NaN_conventions)
    for(const bool propagates : {true, false})
    {
      set_NaN_convention(convention);
      config.ansi_c.NaN_operand_propagates = propagates;
      for(const auto &v : values)
      {
        for(const auto &dest : {sp, dp, hp, f2, f1})
        {
          ieee_floatt folded{v, ieee_floatt::ROUND_TO_EVEN};
          folded.change_spec(dest);

          satcheckt satcheck{null_message_handler};
          float_utilst float_utils{satcheck, v.spec.to_type()};
          float_utils.rounding_mode_bits.set(ieee_floatt::ROUND_TO_EVEN);
          const bvt result_bv =
            float_utils.conversion(float_utils.build_constant(v), dest);
          REQUIRE(satcheck.prop_solve() == propt::resultt::P_SATISFIABLE);
          const ieee_float_valuet encoded = float_utils.get(result_bv);

          const ieee_float_valuet rewritten = evaluate(
            float_bvt{}.conversion(v.to_expr(), rm_expr, v.spec, dest));

          const mp_integer expected =
            propagates ? reference_quieted(v, dest)
                       : ieee_float_valuet::default_NaN(dest).pack();
          INFO(
            (propagates ? "propagating: " : "not propagating: ")
            << integer2binary(v.pack(), v.spec.width()) << " to "
            << dest.width() << " bits");
          REQUIRE(folded.pack() == expected);
          REQUIRE(encoded.pack() == expected);
          REQUIRE(rewritten.pack() == expected);
        }

        ieee_floatt folded{v, ieee_floatt::ROUND_TO_EVEN};
        folded = folded.round_to_integral();

        satcheckt satcheck{null_message_handler};
        float_utilst float_utils{satcheck, v.spec.to_type()};
        float_utils.rounding_mode_bits.set(ieee_floatt::ROUND_TO_EVEN);
        const bvt result_bv =
          float_utils.round_to_integral(float_utils.build_constant(v));
        REQUIRE(satcheck.prop_solve() == propt::resultt::P_SATISFIABLE);
        const ieee_float_valuet encoded = float_utils.get(result_bv);

        const ieee_float_valuet rewritten =
          evaluate(float_bvt{}.round_to_integral(v.to_expr(), rm_expr, v.spec));

        const mp_integer expected =
          propagates ? reference_quieted(v, v.spec)
                     : ieee_float_valuet::default_NaN(v.spec).pack();
        INFO(
          (propagates ? "propagating: " : "not propagating: ")
          << "round_to_integral(" << integer2binary(v.pack(), v.spec.width())
          << ')');
        REQUIRE(folded.pack() == expected);
        REQUIRE(encoded.pack() == expected);
        REQUIRE(rewritten.pack() == expected);
      }
    }

  config.ansi_c = saved;
}

TEST_CASE(
  "Nondeterministic NaN results of WebAssembly",
  "[core][solvers][floatbv][float_utils]")
{
  const auto sp = ieee_float_spect::single_precision();
  const exprt rm_expr =
    from_integer(ieee_floatt::ROUND_TO_EVEN, signedbv_typet{32});
  auto value = [&sp](const mp_integer &bits)
  {
    ieee_float_valuet v{sp};
    v.unpack(bits);
    return v;
  };
  const ieee_float_valuet canonical = value(0xFFC00000),
                          with_payload = value(0xFFC00001),
                          signalling = value(0x7F800003),
                          one = value(0x3F800000);

  const auto saved = config.ansi_c;
  config.ansi_c.NaN_sign_is_nondet = true;
  config.ansi_c.NaN_payload_is_nondet = true;

  // whether a NaN result of a + b can be \p bits, in the propositional and
  // the bit-vector encoding, which must agree
  auto possible = [&](
                    const ieee_float_valuet &a,
                    const ieee_float_valuet &b,
                    const mp_integer &bits)
  {
    satcheckt satcheck{null_message_handler};
    float_utilst float_utils{satcheck, sp.to_type()};
    float_utils.rounding_mode_bits.set(ieee_floatt::ROUND_TO_EVEN);
    const bvt result_bv = float_utils.add(
      float_utils.build_constant(a), float_utils.build_constant(b));
    const literalt is_bits = bv_utilst{satcheck}.equal(
      result_bv, bv_utilst{satcheck}.build_constant(bits, sp.width()));
    const bool encoded =
      satcheck.prop_solve({is_bits}) == propt::resultt::P_SATISFIABLE;

    satcheckt satcheck2{null_message_handler};
    boolbvt boolbv{empty_namespace, satcheck2, null_message_handler};
    // equal_exprt compares the encodings
    boolbv.set_to_true(equal_exprt{
      float_bvt{}.add_sub(false, a.to_expr(), b.to_expr(), rm_expr, sp),
      value(bits).to_expr()});
    const bool rewritten =
      boolbv() == decision_proceduret::resultt::D_SATISFIABLE;

    INFO(
      integer2binary(a.pack(), 32) << " + " << integer2binary(b.pack(), 32)
                                   << " = " << integer2binary(bits, 32));
    REQUIRE(encoded == rewritten);
    return encoded;
  };

  // canonical NaN operands give the canonical NaN, with either sign
  REQUIRE(possible(canonical, one, 0x7FC00000));
  REQUIRE(possible(canonical, one, 0xFFC00000));
  REQUIRE_FALSE(possible(canonical, one, 0xFFC00001));
  REQUIRE(possible(one, canonical, 0x7FC00000));
  REQUIRE_FALSE(possible(canonical, canonical, 0x7FC00004));

  // otherwise, any arithmetic NaN, but no other NaN
  for(const auto &operand : {with_payload, signalling})
  {
    REQUIRE(possible(operand, one, 0x7FC00000));
    REQUIRE(possible(operand, one, 0xFFC00001));
    REQUIRE(possible(operand, canonical, 0x7FFFFFFF));
    REQUIRE(possible(canonical, operand, 0x7FC12345));
    REQUIRE_FALSE(possible(operand, one, 0x7F800003));
    REQUIRE_FALSE(possible(operand, one, 0x7F800000));
  }

  config.ansi_c = saved;
}
