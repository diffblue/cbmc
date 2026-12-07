/*******************************************************************\

Module: Unit tests of the configuration of the target platform

Author: Kiro

\*******************************************************************/

/// \file
/// Unit tests of configt::set: the architecture's predefined macros must
/// agree with the data model selected on the command line.

#include <util/cmdline.h>
#include <util/config.h>
#include <util/exception_utils.h>

#include <testing-utils/use_catch.h>

#include <algorithm>
#include <string>
#include <vector>

/// Sets the global configuration from \p arguments.
static void set_config(std::vector<const char *> arguments)
{
  arguments.insert(arguments.begin(), "unit");
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(
    static_cast<int>(arguments.size()),
    arguments.data(),
    OPT_CONFIG_C_CPP OPT_CONFIG_PLATFORM));
  config.set(cmdline);
}

static bool has_arch_define(const std::string &macro)
{
  const auto &defines = config.ansi_c.arch_defines;
  return std::find(defines.begin(), defines.end(), macro) != defines.end();
}

TEST_CASE("Data model options select the x86 architecture", "[core][util]")
{
  SECTION("--32 on x86_64 selects i386")
  {
    set_config({"--arch", "x86_64", "--os", "linux", "--32"});
    REQUIRE(config.ansi_c.arch == "i386");
    REQUIRE(config.ansi_c.pointer_width == 32);
    REQUIRE(config.ansi_c.long_int_width == 32);
    REQUIRE(has_arch_define("__i386__"));
    REQUIRE_FALSE(has_arch_define("_LP64"));
    REQUIRE_FALSE(has_arch_define("__LP64__"));
    REQUIRE_FALSE(has_arch_define("__x86_64__"));
  }

  SECTION("--LP32 on x86_64 selects i386 and keeps 16-bit int")
  {
    set_config({"--arch", "x86_64", "--os", "linux", "--LP32"});
    REQUIRE(config.ansi_c.arch == "i386");
    REQUIRE(config.ansi_c.int_width == 16);
    REQUIRE(config.ansi_c.pointer_width == 32);
    REQUIRE_FALSE(has_arch_define("__x86_64__"));
  }

  SECTION("--64 on i386 selects x86_64")
  {
    set_config({"--i386-linux", "--64"});
    REQUIRE(config.ansi_c.arch == "x86_64");
    REQUIRE(config.ansi_c.pointer_width == 64);
    REQUIRE(has_arch_define("__x86_64__"));
    REQUIRE_FALSE(has_arch_define("__i386__"));
  }

  SECTION("--32 on Windows x86_64 selects i386")
  {
    set_config({"--winx64", "--32"});
    REQUIRE(config.ansi_c.arch == "i386");
    REQUIRE(has_arch_define("_M_IX86"));
    REQUIRE_FALSE(has_arch_define("_M_X64"));
  }

  SECTION("--32 on x32 keeps x32")
  {
    set_config({"--arch", "x32", "--os", "linux", "--32"});
    REQUIRE(config.ansi_c.arch == "x32");
    REQUIRE(has_arch_define("__ILP32__"));
  }

  SECTION("--32 on other architectures keeps the architecture")
  {
    set_config({"--arch", "arm64", "--os", "linux", "--32"});
    REQUIRE(config.ansi_c.arch == "arm64");
    REQUIRE(config.ansi_c.pointer_width == 32);
  }

  config.set(cmdlinet{});
}

TEST_CASE("Architecture macros are kept apart from -D options", "[core][util]")
{
  set_config({"--arch", "x86_64", "--os", "linux", "-DFOO=1"});
  REQUIRE(
    config.ansi_c.defines == std::list<std::string>{std::string{"FOO=1"}});
  REQUIRE(has_arch_define("__x86_64__"));

  // goto-cc calls set_arch_spec_* after configt::set, e.g. for -m32
  config.ansi_c.set_arch_spec_i386();
  REQUIRE(has_arch_define("__i386__"));
  REQUIRE_FALSE(has_arch_define("__x86_64__"));
  REQUIRE_FALSE(has_arch_define("_LP64"));
  REQUIRE(
    config.ansi_c.defines == std::list<std::string>{std::string{"FOO=1"}});

  config.set(cmdlinet{});
}

TEST_CASE("Data model of Windows targets", "[core][util]")
{
  SECTION("64-bit Windows is LLP64 on arm64 as on x86_64")
  {
    for(const char *arch : {"x86_64", "arm64", "ia64"})
    {
      set_config({"--arch", arch, "--os", "windows"});
      REQUIRE(config.ansi_c.long_int_width == 32);
      REQUIRE(config.ansi_c.pointer_width == 64);
      REQUIRE_FALSE(config.ansi_c.char_is_unsigned);
      REQUIRE(config.ansi_c.wchar_t_width == 16);
      REQUIRE(config.ansi_c.wchar_t_is_unsigned);
      REQUIRE(config.ansi_c.long_double_width == 64);
    }
  }

  SECTION("char is signed on 32-bit Windows on arm")
  {
    set_config({"--arch", "arm", "--os", "windows"});
    REQUIRE(config.ansi_c.long_int_width == 32);
    REQUIRE(config.ansi_c.pointer_width == 32);
    REQUIRE_FALSE(config.ansi_c.char_is_unsigned);
  }

  SECTION("--unsigned-char still applies")
  {
    set_config({"--arch", "arm64", "--os", "windows", "--unsigned-char"});
    REQUIRE(config.ansi_c.char_is_unsigned);
  }

  SECTION("MinGW on x86_64 has a 16-byte long double")
  {
    set_config({"--winx64", "--gcc"});
    REQUIRE(config.ansi_c.long_int_width == 32);
    REQUIRE(config.ansi_c.long_double_width == 128);
  }

  config.set(cmdlinet{});
}

TEST_CASE(
  "Architectures that the Visual Studio flavour does not support",
  "[core][util]")
{
  REQUIRE_THROWS_AS(
    set_config({"--arch", "mips", "--os", "windows"}),
    invalid_command_line_argument_exceptiont);
  REQUIRE_THROWS_AS(
    set_config({"--arch", "loongarch64", "--os", "windows"}),
    invalid_command_line_argument_exceptiont);
  // with GCC as the compiler for Windows, they are accepted
  set_config({"--arch", "mips", "--os", "windows", "--gcc"});
  REQUIRE(config.ansi_c.arch == "mips");

  config.set(cmdlinet{});
}

TEST_CASE("Option clang selects the Clang flavour", "[core][util]")
{
  set_config({"--arch", "x86_64", "--os", "linux", "--clang"});
  REQUIRE(config.ansi_c.mode == configt::ansi_ct::flavourt::CLANG);
  REQUIRE(config.ansi_c.preprocessor == configt::ansi_ct::preprocessort::CLANG);

  set_config({"--arch", "x86_64", "--os", "linux"});
  REQUIRE(config.ansi_c.mode == configt::ansi_ct::flavourt::GCC);

  REQUIRE_THROWS_AS(
    set_config({"--os", "windows", "--gcc", "--clang"}),
    invalid_command_line_argument_exceptiont);

  config.set(cmdlinet{});
}

TEST_CASE("Cray T3E", "[core][util]")
{
  set_config({"--arch", "cray-t3e", "--os", "linux"});
  REQUIRE(config.ansi_c.arch == "cray-t3e");
  REQUIRE(config.ansi_c.short_int_width == 32);
  REQUIRE(config.ansi_c.int_width == 64);
  REQUIRE(config.ansi_c.long_int_width == 64);
  REQUIRE(config.ansi_c.pointer_width == 64);
  REQUIRE(config.ansi_c.long_double_width == 64);
  REQUIRE(config.ansi_c.wchar_t_width == 64);
  REQUIRE_FALSE(config.ansi_c.wchar_t_is_unsigned);
  REQUIRE(
    config.ansi_c.endianness == configt::ansi_ct::endiannesst::IS_BIG_ENDIAN);
  // GCC's port keeps Alpha's signed char
  REQUIRE_FALSE(config.ansi_c.char_is_unsigned);
  REQUIRE(has_arch_define("_CRAYT3E"));

  // other flavours follow Cray's compiler
  set_config({"--arch", "cray-t3e", "--os", "linux", "--clang"});
  REQUIRE(config.ansi_c.char_is_unsigned);

  config.set(cmdlinet{});
}

TEST_CASE("AVR and MSP430", "[core][util]")
{
  SECTION("AVR")
  {
    set_config({"--arch", "avr", "--os", "linux"});
    REQUIRE(config.ansi_c.int_width == 16);
    REQUIRE(config.ansi_c.long_int_width == 32);
    REQUIRE(config.ansi_c.pointer_width == 16);
    REQUIRE(config.ansi_c.double_width == 32);
    REQUIRE(config.ansi_c.long_double_width == 64);
    REQUIRE_FALSE(config.ansi_c.char_is_unsigned);
    REQUIRE(has_arch_define("__AVR__"));

    // clang's long double has 32 bits
    set_config({"--arch", "avr", "--os", "linux", "--clang"});
    REQUIRE(config.ansi_c.long_double_width == 32);
  }

  SECTION("MSP430, small memory model")
  {
    set_config({"--arch", "msp430", "--os", "linux"});
    REQUIRE(config.ansi_c.int_width == 16);
    REQUIRE(config.ansi_c.long_int_width == 32);
    REQUIRE(config.ansi_c.pointer_width == 16);
    REQUIRE(config.ansi_c.double_width == 64);
    REQUIRE(config.ansi_c.long_double_width == 64);
    // char and wchar_t are unsigned in GCC and the EABI
    REQUIRE(config.ansi_c.char_is_unsigned);
    REQUIRE(config.ansi_c.wchar_t_is_unsigned);
    REQUIRE(has_arch_define("__MSP430__"));
    REQUIRE_FALSE(has_arch_define("__MSP430X_LARGE__"));

    // char is unsigned in clang 21 as well, wchar_t is int in clang
    set_config({"--arch", "msp430", "--os", "linux", "--clang"});
    REQUIRE(config.ansi_c.char_is_unsigned);
    REQUIRE_FALSE(config.ansi_c.wchar_t_is_unsigned);
  }

  SECTION("MSP430X, large data model")
  {
    set_config({"--arch", "msp430x", "--os", "linux"});
    REQUIRE(config.ansi_c.int_width == 16);
    REQUIRE(config.ansi_c.pointer_width == 32);
    REQUIRE(has_arch_define("__MSP430X_LARGE__"));
  }

  config.set(cmdlinet{});
}
