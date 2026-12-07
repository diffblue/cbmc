/*******************************************************************\

Module: Unit tests of the C floating-point types

Author: Kiro

\*******************************************************************/

/// \file
/// Unit tests of double_type and long_double_type: they follow the
/// widths in the configuration, which can be 32 bits as on AVR.

#include <util/c_types.h>
#include <util/cmdline.h>
#include <util/config.h>
#include <util/ieee_float.h>

#include <testing-utils/use_catch.h>

TEST_CASE("Floating-point types follow the configured widths", "[core][util]")
{
  config.set(cmdlinet{});
  config.ansi_c.double_width = 64;
  config.ansi_c.long_double_width = 64;
  REQUIRE(
    ieee_float_spect{double_type()} == ieee_float_spect::double_precision());
  REQUIRE(
    ieee_float_spect{long_double_type()} ==
    ieee_float_spect::double_precision());

  config.ansi_c.double_width = 32;
  config.ansi_c.long_double_width = 32;
  REQUIRE(
    ieee_float_spect{double_type()} == ieee_float_spect::single_precision());
  REQUIRE(
    ieee_float_spect{long_double_type()} ==
    ieee_float_spect::single_precision());
  // the C type is kept, so that double and float remain distinct types
  REQUIRE(double_type().get(ID_C_c_type) == ID_double);
  REQUIRE(long_double_type().get(ID_C_c_type) == ID_long_double);

  config.set(cmdlinet{});
}
