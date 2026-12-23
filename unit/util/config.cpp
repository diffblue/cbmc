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

TEST_CASE("Sign of NaN results by architecture", "[core][util]")
{
  SECTION("x86: propagates, the default NaN is negative")
  {
    for(const char *arch : {"i386", "x86_64", "x32"})
    {
      set_config({"--arch", arch, "--os", "linux"});
      REQUIRE(config.ansi_c.NaN_operand_sign_propagates);
      REQUIRE(config.ansi_c.default_NaN_is_negative);
      REQUIRE_FALSE(config.ansi_c.NaN_sign_is_nondet);
    }
  }

  SECTION("arm64: propagates, the default NaN is positive")
  {
    set_config({"--arch", "arm64", "--os", "linux"});
    REQUIRE(config.ansi_c.NaN_operand_sign_propagates);
    REQUIRE_FALSE(config.ansi_c.default_NaN_is_negative);
  }

  SECTION("riscv64: the canonical NaN, which is positive")
  {
    set_config({"--arch", "riscv64", "--os", "linux"});
    REQUIRE_FALSE(config.ansi_c.NaN_operand_sign_propagates);
    REQUIRE_FALSE(config.ansi_c.default_NaN_is_negative);
  }

  SECTION("changing the architecture resets the settings")
  {
    config.set_arch("x86_64");
    config.set_arch("none");
    REQUIRE(config.ansi_c.NaN_operand_sign_propagates);
    REQUIRE_FALSE(config.ansi_c.default_NaN_is_negative);
    config.set_arch("riscv64");
    config.set_arch("arm64");
    REQUIRE(config.ansi_c.NaN_operand_sign_propagates);
  }

  SECTION("--nan-with-nondet-sign")
  {
    set_config({"--arch", "x86_64", "--os", "linux", "--nan-with-nondet-sign"});
    REQUIRE(config.ansi_c.NaN_sign_is_nondet);
    // the architecture's settings are kept, but do not apply
    REQUIRE(config.ansi_c.default_NaN_is_negative);
    set_config({"--arch", "x86_64", "--os", "linux"});
    REQUIRE_FALSE(config.ansi_c.NaN_sign_is_nondet);
  }

  config.set(cmdlinet{});
}
