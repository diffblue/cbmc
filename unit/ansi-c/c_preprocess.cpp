/*******************************************************************\

Module: Unit tests of the options for gcc and clang preprocessing

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests of gcc_clang_target_macro_options: the macros that gcc or
/// clang of the host predefine must describe CBMC's target once the options
/// are applied.

#include <util/cmdline.h>
#include <util/config.h>

#include <ansi-c/c_preprocess.h>
#include <testing-utils/use_catch.h>

#include <map>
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

/// Restores the global configuration when it goes out of scope, also when a
/// REQUIRE fails.
class restore_configt
{
public:
  restore_configt() : saved(config)
  {
  }

  ~restore_configt()
  {
    config = saved;
  }

private:
  const configt saved;
};

using macrost = std::map<std::string, std::string>;

/// The macros that result from applying \p options in order to the
/// predefined macros \p macros, as gcc and clang do for `-D` and `-U`.
static macrost
apply_options(macrost macros, const std::vector<std::string> &options)
{
  for(const auto &option : options)
  {
    REQUIRE(option.size() > 2);
    const std::string macro = option.substr(2);
    if(option.compare(0, 2, "-U") == 0)
      macros.erase(macro);
    else
    {
      REQUIRE(option.compare(0, 2, "-D") == 0);
      const auto equals = macro.find('=');
      if(equals == std::string::npos)
        macros[macro] = "1";
      else
        macros[macro.substr(0, equals)] = macro.substr(equals + 1);
    }
  }
  return macros;
}

/// The byte-order macros that gcc for a little-endian host predefines,
/// e.g., for x86_64 or arm64.
static const macrost gcc_little_endian_host = {
  {"__BYTE_ORDER__", "__ORDER_LITTLE_ENDIAN__"},
  {"__FLOAT_WORD_ORDER__", "__ORDER_LITTLE_ENDIAN__"}};

/// The byte-order macros that gcc for ppc64le predefines.
static const macrost gcc_ppc64le_host = {
  {"__BYTE_ORDER__", "__ORDER_LITTLE_ENDIAN__"},
  {"__FLOAT_WORD_ORDER__", "__ORDER_LITTLE_ENDIAN__"},
  {"__LITTLE_ENDIAN__", "1"}};

/// The byte-order macros that gcc for ppc64 predefines.
static const macrost gcc_ppc64_host = {
  {"__BYTE_ORDER__", "__ORDER_BIG_ENDIAN__"},
  {"__FLOAT_WORD_ORDER__", "__ORDER_BIG_ENDIAN__"},
  {"__BIG_ENDIAN__", "1"}};

/// The byte-order macros that clang for a little-endian host predefines.
static const macrost clang_little_endian_host = {
  {"__BYTE_ORDER__", "__ORDER_LITTLE_ENDIAN__"},
  {"__LITTLE_ENDIAN__", "1"}};

static const auto gcc = configt::ansi_ct::preprocessort::GCC;
static const auto clang = configt::ansi_ct::preprocessort::CLANG;
static const bool big_endian = true;
static const bool little_endian = false;
static const bool endian_macro = true;
static const bool no_endian_macro = false;

/// Requires that applying the options for \p preprocessor to the macros
/// \p host that it predefines yields the byte-order macros that it predefines
/// for a target whose byte order is big-endian iff \p is_big_endian, with
/// `__BIG_ENDIAN__` or `__LITTLE_ENDIAN__` iff \p has_endian_macro.
static void require_target_byte_order(
  const macrost &host,
  configt::ansi_ct::preprocessort preprocessor,
  bool is_big_endian,
  bool has_endian_macro)
{
  const macrost macros =
    apply_options(host, gcc_clang_target_macro_options(preprocessor));
  const std::string byte_order =
    is_big_endian ? "__ORDER_BIG_ENDIAN__" : "__ORDER_LITTLE_ENDIAN__";
  REQUIRE(macros.count("__BYTE_ORDER__") == 1);
  REQUIRE(macros.at("__BYTE_ORDER__") == byte_order);
  if(preprocessor == clang)
    REQUIRE(macros.count("__FLOAT_WORD_ORDER__") == 0);
  else
  {
    REQUIRE(macros.count("__FLOAT_WORD_ORDER__") == 1);
    REQUIRE(macros.at("__FLOAT_WORD_ORDER__") == byte_order);
  }
  const std::string own =
    is_big_endian ? "__BIG_ENDIAN__" : "__LITTLE_ENDIAN__";
  const std::string other =
    is_big_endian ? "__LITTLE_ENDIAN__" : "__BIG_ENDIAN__";
  REQUIRE(macros.count(own) == (has_endian_macro ? 1 : 0));
  REQUIRE(macros.count(other) == 0);
}

TEST_CASE(
  "gcc_clang_target_macro_options describes the target's byte order",
  "[core][ansi-c][c_preprocess]")
{
  const restore_configt restore_config;

  SECTION("gcc, big-endian architecture without endian macro")
  {
    set_config({"--arch", "s390x", "--os", "linux"});
    require_target_byte_order(
      gcc_little_endian_host, gcc, big_endian, no_endian_macro);
  }

  SECTION("gcc, powerpc (32-bit) defines __BIG_ENDIAN__")
  {
    set_config({"--arch", "powerpc", "--os", "linux"});
    require_target_byte_order(
      gcc_little_endian_host, gcc, big_endian, endian_macro);
  }

  SECTION("gcc, ppc64 with --little-endian defines __LITTLE_ENDIAN__")
  {
    set_config({"--arch", "ppc64", "--os", "linux", "--little-endian"});
    require_target_byte_order(
      gcc_little_endian_host, gcc, little_endian, endian_macro);
  }

  SECTION("gcc, ppc64le with --big-endian defines __BIG_ENDIAN__")
  {
    set_config({"--arch", "ppc64le", "--os", "linux", "--big-endian"});
    require_target_byte_order(
      gcc_little_endian_host, gcc, big_endian, endian_macro);
  }

  SECTION("gcc on ppc64le, x86_64 target: no __LITTLE_ENDIAN__")
  {
    set_config({"--arch", "x86_64", "--os", "linux"});
    require_target_byte_order(
      gcc_ppc64le_host, gcc, little_endian, no_endian_macro);
  }

  SECTION("gcc on ppc64, s390x target: no __BIG_ENDIAN__")
  {
    set_config({"--arch", "s390x", "--os", "linux"});
    require_target_byte_order(gcc_ppc64_host, gcc, big_endian, no_endian_macro);
  }

  SECTION("gcc, sh4 defines __LITTLE_ENDIAN__")
  {
    set_config({"--arch", "sh4", "--os", "linux"});
    require_target_byte_order(
      gcc_little_endian_host, gcc, little_endian, endian_macro);
  }

  SECTION("gcc, hppa defines __BIG_ENDIAN__")
  {
    set_config({"--arch", "hppa", "--os", "linux"});
    require_target_byte_order(
      gcc_little_endian_host, gcc, big_endian, endian_macro);
  }

  SECTION("clang, big-endian architecture")
  {
    set_config({"--arch", "s390x", "--os", "freebsd"});
    require_target_byte_order(
      clang_little_endian_host, clang, big_endian, endian_macro);
  }

  SECTION("clang, ppc64 with --little-endian")
  {
    set_config({"--arch", "ppc64", "--os", "freebsd", "--little-endian"});
    require_target_byte_order(
      clang_little_endian_host, clang, little_endian, endian_macro);
  }

  SECTION("clang, powerpc for macOS")
  {
    set_config({"--arch", "powerpc", "--os", "macos"});
    require_target_byte_order(
      clang_little_endian_host, clang, big_endian, endian_macro);
  }

  SECTION("without a byte order, the preprocessor's macros are kept")
  {
    set_config({"--arch", "none"});
    const auto macros =
      apply_options(gcc_ppc64le_host, gcc_clang_target_macro_options(gcc));
    for(const auto &macro : gcc_ppc64le_host)
      REQUIRE(macros.at(macro.first) == macro.second);
    REQUIRE(macros.count("__BIG_ENDIAN__") == 0);
  }
}

TEST_CASE(
  "gcc_clang_target_macro_options defines _LP64 iff the data model is LP64",
  "[core][ansi-c][c_preprocess]")
{
  const restore_configt restore_config;
  const macrost lp64_host = {{"_LP64", "1"}, {"__LP64__", "1"}};

  SECTION("--LLP64 on x86_64 undefines the architecture's _LP64")
  {
    set_config({"--arch", "x86_64", "--os", "linux", "--LLP64"});
    const auto macros =
      apply_options(lp64_host, gcc_clang_target_macro_options(gcc));
    REQUIRE(macros.count("_LP64") == 0);
    REQUIRE(macros.count("__LP64__") == 0);
    REQUIRE(macros.count("__x86_64__") == 1);
  }

  SECTION("x86_64 defines _LP64")
  {
    set_config({"--arch", "x86_64", "--os", "linux"});
    const auto macros = apply_options({}, gcc_clang_target_macro_options(gcc));
    REQUIRE(macros.count("_LP64") == 1);
    REQUIRE(macros.count("__LP64__") == 1);
  }
}
