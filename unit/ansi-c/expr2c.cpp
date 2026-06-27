/*******************************************************************\

Module: Unit test for expr2c

Author: Diffblue

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/ieee_float.h>
#include <util/std_code.h>

#include <ansi-c/expr2c.h>
#include <ansi-c/gcc_types.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

TEST_CASE("rol_2_c_conversion_unsigned", "[core][ansi-c][expr2c]")
{
  auto lhs = from_integer(31, unsignedbv_typet(32));
  auto rhs = from_integer(3, unsignedbv_typet(32));
  auto rol = shift_exprt(lhs, ID_rol, rhs);
  CHECK(expr2c(rol, empty_namespace) == "31 << 3 % 32 | 31 >> 32 - 3 % 32");
}

TEST_CASE("rol_2_c_conversion_signed", "[core][ansi-c][expr2c]")
{
  // The config lines are necessary since when we do casting from signed
  // to unsigned in the rol/ror bit twiddling we need to output a
  // suitable cast type (e.g. "unsigned int" and not
  // "unsigned __CPROVER_bitvector").
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_i386();
  auto lhs = from_integer(31, signedbv_typet(8));
  auto rhs = from_integer(3, signedbv_typet(8));
  auto rol = shift_exprt(lhs, ID_rol, rhs);
  CHECK(
    expr2c(rol, empty_namespace) ==
    "(unsigned char)31 << 3 % 8 | (unsigned char)31 >> 8 - 3 % 8");
}

TEST_CASE("ror_2_c_conversion_unsigned", "[core][ansi-c][expr2c]")
{
  auto lhs = from_integer(31, unsignedbv_typet(32));
  auto rhs = from_integer(3, unsignedbv_typet(32));
  auto ror = shift_exprt(lhs, ID_ror, rhs);
  CHECK(expr2c(ror, empty_namespace) == "31 >> 3 % 32 | 31 << 32 - 3 % 32");
}

TEST_CASE("ror_2_c_conversion_signed", "[core][ansi-c][expr2c]")
{
  // The config lines are necessary since when we do casting from signed
  // to unsigned in the rol/ror bit twiddling we need to output a
  // suitable cast type (e.g. "unsigned int" and not
  // "unsigned __CPROVER_bitvector").
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_i386();
  auto lhs = from_integer(31, integer_bitvector_typet(ID_signedbv, 32));
  auto rhs = from_integer(3, integer_bitvector_typet(ID_signedbv, 32));
  auto ror = shift_exprt(lhs, ID_ror, rhs);
  CHECK(
    expr2c(ror, empty_namespace) ==
    "(unsigned int)31 >> 3 % 32 | (unsigned int)31 << 32 - 3 % 32");
}

TEST_CASE("floating-point types to C", "[core][ansi-c][expr2c]")
{
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_x86_64();
  // _Float128 has the width of long double on x86_64, but is not it
  CHECK(type2c(gcc_float128_type(), empty_namespace) == "_Float128");
  CHECK(type2c(gcc_float32_type(), empty_namespace) == "_Float32");
  CHECK(type2c(long_double_type(), empty_namespace) == "long double");
  // a format of no C type, and its declarator
  const floatbv_typet other = ieee_float_spect{20, 7}.to_type();
  CHECK(type2c(other, empty_namespace) == CPROVER_PREFIX "floatbv[28][20]");
  CHECK(
    expr2c(code_frontend_declt{symbol_exprt{"x", other}}, empty_namespace) ==
    CPROVER_PREFIX "floatbv[28][20] x;");
}

TEST_CASE("overflow predicates to C", "[core][ansi-c][expr2c]")
{
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_i386();

  const symbol_exprt x{"x", signed_int_type()};
  const symbol_exprt y{"y", signed_int_type()};
  CHECK(
    expr2c(plus_overflow_exprt{x, y}, empty_namespace) == CPROVER_PREFIX
    "overflow_plus(x, y)");
  CHECK(
    expr2c(minus_overflow_exprt{x, y}, empty_namespace) == CPROVER_PREFIX
    "overflow_minus(x, y)");
  CHECK(
    expr2c(mult_overflow_exprt{x, y}, empty_namespace) == CPROVER_PREFIX
    "overflow_mult(x, y)");
  CHECK(
    expr2c(shl_overflow_exprt{x, y}, empty_namespace) == CPROVER_PREFIX
    "overflow_shl(x, y)");
  CHECK(
    expr2c(div_overflow_exprt{x, y}, empty_namespace) == CPROVER_PREFIX
    "overflow_div(x, y)");
  CHECK(
    expr2c(unary_minus_overflow_exprt{x}, empty_namespace) == CPROVER_PREFIX
    "overflow_unary_minus(x)");
  CHECK(
    expr2c(not_exprt{plus_overflow_exprt{x, y}}, empty_namespace) ==
    "!" CPROVER_PREFIX "overflow_plus(x, y)");

  // the usual arithmetic conversions do not change long long operands
  const symbol_exprt l{"l", unsigned_long_long_int_type()};
  CHECK(
    expr2c(plus_overflow_exprt{l, l}, empty_namespace) == CPROVER_PREFIX
    "overflow_plus(l, l)");

  // but they do change narrower ones, and ones of non-standard width
  const symbol_exprt c{"c", signed_char_type()};
  CHECK(
    expr2c(plus_overflow_exprt{c, c}, empty_namespace) ==
    "__builtin_add_overflow_p(c, c, (signed char)0)");
  CHECK(
    expr2c(minus_overflow_exprt{c, c}, empty_namespace) ==
    "__builtin_sub_overflow_p(c, c, (signed char)0)");
  const symbol_exprt b{"b", unsignedbv_typet{40}};
  CHECK(
    expr2c(mult_overflow_exprt{b, b}, empty_namespace) ==
    "__builtin_mul_overflow_p(b, b, (unsigned " CPROVER_PREFIX
    "bitvector[40])0)");
}
