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
#include <cstdint>
#include <string>
#include <utility>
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
      REQUIRE(config.ansi_c.NaN_operand_propagates);
      REQUIRE(config.ansi_c.default_NaN_pattern == 0b11000000);
      REQUIRE_FALSE(config.ansi_c.NaN_sign_is_nondet);
    }
  }

  SECTION("arm64: propagates, the default NaN is positive")
  {
    set_config({"--arch", "arm64", "--os", "linux"});
    REQUIRE(config.ansi_c.NaN_operand_propagates);
    REQUIRE(config.ansi_c.default_NaN_pattern == 0b01000000);
  }

  SECTION("riscv64: the canonical NaN, which is positive")
  {
    set_config({"--arch", "riscv64", "--os", "linux"});
    REQUIRE_FALSE(config.ansi_c.NaN_operand_propagates);
    REQUIRE(config.ansi_c.default_NaN_pattern == 0b01000000);
  }

  SECTION("changing the architecture resets the settings")
  {
    config.set_arch("hppa");
    config.set_arch("none");
    REQUIRE(config.ansi_c.NaN_operand_propagates);
    REQUIRE(config.ansi_c.default_NaN_pattern == 0b01000000);
    REQUIRE_FALSE(config.ansi_c.signalling_NaN_bit_is_one);
    config.set_arch("riscv64");
    config.set_arch("arm64");
    REQUIRE(config.ansi_c.NaN_operand_propagates);
  }

  SECTION("--nan-with-nondet-sign")
  {
    set_config({"--arch", "x86_64", "--os", "linux", "--nan-with-nondet-sign"});
    REQUIRE(config.ansi_c.NaN_sign_is_nondet);
    // the architecture's settings are kept, but do not apply to the sign
    REQUIRE(config.ansi_c.default_NaN_pattern == 0b11000000);
    // also when the architecture changes, e.g., as read from a goto binary
    config.set_arch("arm64");
    REQUIRE(config.ansi_c.NaN_sign_is_nondet);
    set_config({"--arch", "x86_64", "--os", "linux"});
    REQUIRE_FALSE(config.ansi_c.NaN_sign_is_nondet);
  }

  SECTION("WebAssembly: the sign and the payload are nondeterministic")
  {
    set_config({"--arch", "emscripten", "--os", "linux"});
    REQUIRE(config.ansi_c.NaN_sign_is_nondet);
    REQUIRE(config.ansi_c.NaN_payload_is_nondet);
    REQUIRE_FALSE(config.ansi_c.NaN_sign_is_nondet_requested);
    config.set_arch("x86_64");
    REQUIRE_FALSE(config.ansi_c.NaN_sign_is_nondet);
    REQUIRE_FALSE(config.ansi_c.NaN_payload_is_nondet);
    config.set_arch("emscripten");
    REQUIRE(config.ansi_c.NaN_sign_is_nondet);
    REQUIRE(config.ansi_c.NaN_payload_is_nondet);
  }

  SECTION("--nan-with-nondet-sign does not make the payload nondeterministic")
  {
    set_config({"--arch", "x86_64", "--os", "linux", "--nan-with-nondet-sign"});
    REQUIRE(config.ansi_c.NaN_result_is_nondet());
    REQUIRE_FALSE(config.ansi_c.NaN_payload_is_nondet);
  }

  config.set(cmdlinet{});
}

TEST_CASE(
  "Which NaN operand a NaN result takes the sign of, by architecture",
  "[core][util]")
{
  using rule2t = configt::ansi_ct::NaN_2_operand_rulet;
  using rule3t = configt::ansi_ct::NaN_3_operand_rulet;
  using inf_zerot = configt::ansi_ct::NaN_inf_zero_rulet;

  struct expectedt
  {
    const char *arch;
    rule2t rule2;
    rule3t rule3;
    inf_zerot inf_zero;
  };

  // the settings of QEMU's targets (and, for x86, of the Intel SDM), see
  // the set_arch_spec_* functions
  const std::vector<expectedt> expected{
    {"i386", rule2t::AB, rule3t::ABC, inf_zerot::INPUT_NAN},
    {"x86_64", rule2t::AB, rule3t::ABC, inf_zerot::INPUT_NAN},
    {"x32", rule2t::AB, rule3t::ABC, inf_zerot::INPUT_NAN},
    {"arm64", rule2t::S_AB, rule3t::S_CAB, inf_zerot::DEFAULT_NAN_IF_QUIET},
    {"armhf", rule2t::S_AB, rule3t::S_CAB, inf_zerot::DEFAULT_NAN_IF_QUIET},
    {"ppc64le", rule2t::AB, rule3t::ACB, inf_zerot::INPUT_NAN},
    {"s390x", rule2t::S_AB, rule3t::S_ABC, inf_zerot::DEFAULT_NAN},
    {"sparc64", rule2t::S_BA, rule3t::S_CBA, inf_zerot::INPUT_NAN},
    {"alpha", rule2t::BA, rule3t::CBA, inf_zerot::INPUT_NAN},
    {"hppa", rule2t::S_AB, rule3t::ABC, inf_zerot::INPUT_NAN},
    {"loongarch64", rule2t::S_AB, rule3t::S_CAB, inf_zerot::INPUT_NAN},
    {"none", rule2t::AB, rule3t::ABC, inf_zerot::INPUT_NAN}};

  for(const auto &e : expected)
  {
    set_config({"--arch", e.arch, "--os", "linux"});
    INFO(e.arch);
    REQUIRE(config.ansi_c.NaN_operand_propagates);
    REQUIRE(config.ansi_c.NaN_2_operand_rule == e.rule2);
    REQUIRE(config.ansi_c.NaN_3_operand_rule == e.rule3);
    REQUIRE(config.ansi_c.NaN_inf_zero_rule == e.inf_zero);
  }

  // these always return the default NaN
  for(const char *arch : {"riscv64", "mips64el", "mips", "sh4"})
  {
    set_config({"--arch", arch, "--os", "linux"});
    INFO(arch);
    REQUIRE_FALSE(config.ansi_c.NaN_operand_propagates);
  }

  SECTION("the order of precedence of the operands")
  {
    using precedencet = configt::ansi_ct::NaN_operand_precedencet;
    auto precedence = [](std::size_t n)
    { return config.ansi_c.NaN_operand_precedence(n); };
    auto equal = [](const precedencet &p, bool s, std::vector<std::size_t> o)
    { return p.signalling_first == s && p.order == o; };

    REQUIRE(equal(precedence(1), false, {0}));

    config.ansi_c.NaN_2_operand_rule = rule2t::BA;
    REQUIRE(equal(precedence(2), false, {1, 0}));
    config.ansi_c.NaN_2_operand_rule = rule2t::S_AB;
    REQUIRE(equal(precedence(2), true, {0, 1}));

    // the enumerators are named after the order, as in QEMU
    const std::vector<std::pair<rule3t, std::string>> rules3{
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
    for(const auto &rule : rules3)
    {
      config.ansi_c.NaN_3_operand_rule = rule.first;
      const bool s = rule.second.size() == 5;
      std::vector<std::size_t> order;
      for(const char c : rule.second.substr(s ? 2 : 0))
        order.push_back(static_cast<std::size_t>(c - 'a'));
      INFO(rule.second);
      REQUIRE(equal(precedence(3), s, order));
    }
  }

  config.set(cmdlinet{});
}

TEST_CASE("Encoding of NaNs by architecture", "[core][util]")
{
  struct expectedt
  {
    const char *arch;
    std::uint8_t default_NaN_pattern;
    bool signalling_NaN_bit_is_one;
  };

  // QEMU's default_nan_pattern and float_snan_bit_is_one, see the
  // set_arch_spec_* functions
  const std::vector<expectedt> expected{
    {"i386", 0b11000000, false},       {"x86_64", 0b11000000, false},
    {"x32", 0b11000000, false},        {"arm64", 0b01000000, false},
    {"armhf", 0b01000000, false},      {"ppc64le", 0b01000000, false},
    {"s390", 0b01000000, false},       {"s390x", 0b01000000, false},
    {"sparc64", 0b01111111, false},    {"alpha", 0b01000000, false},
    {"hppa", 0b00100000, true},        {"loongarch64", 0b01000000, false},
    {"riscv64", 0b01000000, false},    {"mips", 0b00111111, true},
    {"mips64el", 0b00111111, true},    {"sh4", 0b00111111, true},
    {"emscripten", 0b01000000, false}, {"ia64", 0b01000000, false},
    {"v850", 0b01000000, false},       {"none", 0b01000000, false}};

  for(const auto &e : expected)
  {
    set_config({"--arch", e.arch, "--os", "linux"});
    INFO(e.arch);
    REQUIRE(config.ansi_c.default_NaN_pattern == e.default_NaN_pattern);
    REQUIRE(
      config.ansi_c.signalling_NaN_bit_is_one == e.signalling_NaN_bit_is_one);
  }

  config.set(cmdlinet{});
}

TEST_CASE("NaN results of evaluations during translation", "[core][util]")
{
  using rule2t = configt::ansi_ct::NaN_2_operand_rulet;

  // the rule of the compiler, which does not depend on the architecture
  // except for the encoding of NaNs with GCC
  auto check_compiler_rule = [](
                               std::uint8_t default_NaN_pattern,
                               bool signalling_NaN_bit_is_one,
                               bool product_sign)
  {
    const translation_time_NaN_rulet NaN_rule;
    REQUIRE(config.ansi_c.NaN_operand_propagates);
    REQUIRE(config.ansi_c.NaN_2_operand_rule == rule2t::AB);
    REQUIRE_FALSE(config.ansi_c.NaN_sign_is_nondet);
    REQUIRE_FALSE(config.ansi_c.NaN_payload_is_nondet);
    REQUIRE(config.ansi_c.default_NaN_pattern == default_NaN_pattern);
    REQUIRE(
      config.ansi_c.signalling_NaN_bit_is_one == signalling_NaN_bit_is_one);
    REQUIRE_FALSE(config.ansi_c.quieting_sets_second_NaN_bit);
    REQUIRE(config.ansi_c.default_NaN_widens_to_default_NaN);
    REQUIRE(config.ansi_c.invalid_product_NaN_has_product_sign == product_sign);
  };

  SECTION("GCC: the sign of the product for invalid products")
  {
    for(const char *arch : {"x86_64", "arm64", "riscv64", "sparc64"})
    {
      set_config({"--arch", arch, "--os", "linux"});
      INFO(arch);
      const bool propagates = config.ansi_c.NaN_operand_propagates;
      const auto pattern = config.ansi_c.default_NaN_pattern;
      const rule2t rule2 = config.ansi_c.NaN_2_operand_rule;
      check_compiler_rule(0b01000000, false, true);
      // the architecture's rule is restored
      REQUIRE(config.ansi_c.NaN_operand_propagates == propagates);
      REQUIRE(config.ansi_c.default_NaN_pattern == pattern);
      REQUIRE(config.ansi_c.NaN_2_operand_rule == rule2);
      REQUIRE(config.ansi_c.quieting_sets_second_NaN_bit);
      REQUIRE_FALSE(config.ansi_c.default_NaN_widens_to_default_NaN);
      REQUIRE_FALSE(config.ansi_c.invalid_product_NaN_has_product_sign);
    }
  }

  SECTION("GCC: the encoding of HPPA, SH-4 and legacy MIPS")
  {
    // mips_single_format and the like in gcc/real.cc
    for(const char *arch : {"hppa", "sh4", "mips", "mips64el"})
    {
      set_config({"--arch", arch, "--os", "linux"});
      INFO(arch);
      const auto pattern = config.ansi_c.default_NaN_pattern;
      check_compiler_rule(0b00111111, true, true);
      REQUIRE(config.ansi_c.default_NaN_pattern == pattern);
      REQUIRE(config.ansi_c.signalling_NaN_bit_is_one);
    }
  }

  SECTION("Clang: a positive NaN for invalid operations")
  {
    set_config({"--arch", "x86_64", "--os", "macos"});
    check_compiler_rule(0b01000000, false, false);
    REQUIRE(config.ansi_c.default_NaN_pattern == 0b11000000);
  }

  SECTION("Clang: the encoding of IEEE 754-2008 also for legacy MIPS")
  {
    set_config({"--arch", "mips", "--os", "freebsd"});
    check_compiler_rule(0b01000000, false, false);
    REQUIRE(config.ansi_c.default_NaN_pattern == 0b00111111);
    REQUIRE(config.ansi_c.signalling_NaN_bit_is_one);
  }

  SECTION("Visual Studio: a negative NaN for invalid operations")
  {
    set_config({"--arch", "x86_64", "--os", "windows"});
    check_compiler_rule(0b11000000, false, false);
  }

  SECTION("--nan-with-nondet-sign and WebAssembly do not apply")
  {
    set_config({"--arch", "x86_64", "--os", "linux", "--nan-with-nondet-sign"});
    check_compiler_rule(0b01000000, false, true);
    REQUIRE(config.ansi_c.NaN_sign_is_nondet);
    set_config({"--arch", "emscripten", "--os", "linux"});
    check_compiler_rule(0b01000000, false, true);
    REQUIRE(config.ansi_c.NaN_sign_is_nondet);
    REQUIRE(config.ansi_c.NaN_payload_is_nondet);
  }

  SECTION("nested")
  {
    set_config({"--arch", "riscv64", "--os", "linux"});
    {
      const translation_time_NaN_rulet outer;
      check_compiler_rule(0b01000000, false, true);
      // the inner one restores the rule of the outer one
      REQUIRE(config.ansi_c.NaN_operand_propagates);
      REQUIRE(config.ansi_c.invalid_product_NaN_has_product_sign);
      REQUIRE(config.ansi_c.default_NaN_widens_to_default_NaN);
    }
    REQUIRE_FALSE(config.ansi_c.NaN_operand_propagates);
    REQUIRE_FALSE(config.ansi_c.invalid_product_NaN_has_product_sign);
    REQUIRE_FALSE(config.ansi_c.default_NaN_widens_to_default_NaN);
  }

  SECTION("changing the architecture resets the rules of the compiler")
  {
    set_config({"--arch", "x86_64", "--os", "linux"});
    config.ansi_c.invalid_product_NaN_has_product_sign = true;
    config.ansi_c.quieting_sets_second_NaN_bit = false;
    config.ansi_c.default_NaN_widens_to_default_NaN = true;
    config.set_arch("arm64");
    REQUIRE_FALSE(config.ansi_c.invalid_product_NaN_has_product_sign);
    REQUIRE(config.ansi_c.quieting_sets_second_NaN_bit);
    REQUIRE_FALSE(config.ansi_c.default_NaN_widens_to_default_NaN);
  }

  config.set(cmdlinet{});
}
