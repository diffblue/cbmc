/*******************************************************************\

Module: Unit test for expr2c

Author: Diffblue

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/byte_operators.h>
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

TEST_CASE("vector bit casts to C", "[core][ansi-c][expr2c]")
{
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_x86_64();
  const typet index_type = c_index_type();
  const vector_typet v8qu{
    index_type, unsigned_char_type(), from_integer(8, index_type)};
  const symbol_exprt v{"v", v8qu};
  const unsignedbv_typet u64{64};
  const symbol_exprt x{"x", u64};
  const exprt zero = from_integer(0, index_type);
  const std::string v8qu_string =
    "unsigned char __attribute__((vector_size (8l*sizeof(unsigned char))))";

  // the C front-end's bit casts between vectors and integers of the same
  // size print as casts
  CHECK(
    expr2c(
      byte_extract_exprt{ID_byte_extract_little_endian, x, zero, 8, v8qu},
      empty_namespace) == "(" + v8qu_string + ")x");
  CHECK(
    expr2c(
      byte_extract_exprt{ID_byte_extract_little_endian, v, zero, 8, u64},
      empty_namespace) == "(unsigned long int)v");
  CHECK(
    expr2c(
      plus_exprt{
        byte_extract_exprt{ID_byte_extract_little_endian, v, zero, 8, u64}, x},
      empty_namespace) == "(unsigned long int)v + x");
  CHECK(
    expr2c(
      byte_extract_exprt{
        ID_byte_extract_little_endian, plus_exprt{x, x}, zero, 8, v8qu},
      empty_namespace) == "(" + v8qu_string + ")(x + x)");

  // other byte extracts do not
  const unsignedbv_typet u32{32};
  CHECK(
    expr2c(
      byte_extract_exprt{ID_byte_extract_big_endian, v, zero, 8, u64},
      empty_namespace) == "byte_extract_big_endian(v, 0l, unsigned long int)");
  CHECK(
    expr2c(
      byte_extract_exprt{
        ID_byte_extract_little_endian, v, from_integer(1, index_type), 8, u32},
      empty_namespace) == "byte_extract_little_endian(v, 1l, unsigned int)");
  CHECK(
    expr2c(
      byte_extract_exprt{ID_byte_extract_little_endian, v, zero, 8, u32},
      empty_namespace) == "byte_extract_little_endian(v, 0l, unsigned int)");
  CHECK(
    expr2c(
      byte_extract_exprt{
        ID_byte_extract_little_endian, v, zero, 8, double_type()},
      empty_namespace) == "byte_extract_little_endian(v, 0l, double)");
}
