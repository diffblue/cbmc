/*******************************************************************\

Module: Unit tests of src/goto-cc/ms_cl_cmdline.cpp

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests of src/goto-cc/ms_cl_cmdline.cpp

#include <goto-cc/ms_cl_cmdline.h>
#include <testing-utils/use_catch.h>

#include <list>
#include <string>
#include <vector>

/// Parse the CL options \p arguments into \p cmdline.
static void
parse(ms_cl_cmdlinet &cmdline, const std::vector<std::string> &arguments)
{
  std::vector<const char *> argv{"goto-cl"};
  for(const auto &argument : arguments)
    argv.push_back(argument.c_str());
  cmdline.parse(static_cast<int>(argv.size()), argv.data());
}

using valuest = std::list<std::string>;

TEST_CASE(
  "CL options match the longest prefix",
  "[core][goto-cc][ms_cl_cmdline]")
{
  ms_cl_cmdlinet cmdline;
  parse(
    cmdline,
    {"/Wall",
     "/WX-",
     "-W4",
     "/Wv:18",
     "/EP",
     "/EHsc",
     "/wd4996",
     "/MDd",
     "/Dfoo",
     "/Fofoo.obj",
     "/c",
     "main.c"});

  REQUIRE(cmdline.isset("Wall"));
  REQUIRE(cmdline.get_values("WX") == valuest{"-"});
  REQUIRE(cmdline.get_values('W') == valuest{"4"});
  REQUIRE(cmdline.get_values("Wv") == valuest{":18"});
  REQUIRE(cmdline.isset("EP"));
  REQUIRE_FALSE(cmdline.isset('E'));
  REQUIRE(cmdline.get_values("EHs") == valuest{"c"});
  REQUIRE(cmdline.get_values("wd") == valuest{"4996"});
  REQUIRE_FALSE(cmdline.isset('w'));
  REQUIRE(cmdline.isset("MDd"));
  REQUIRE_FALSE(cmdline.isset("MD"));
  REQUIRE(cmdline.get_values('D') == valuest{"foo"});
  REQUIRE(cmdline.get_values("Fo") == valuest{"foo.obj"});
  REQUIRE(cmdline.isset('c'));
  REQUIRE(cmdline.args == std::vector<std::string>{"main.c"});
}

TEST_CASE(
  "The last of /w, /W<n> and /Wall sets the warning level",
  "[core][goto-cc][ms_cl_cmdline]")
{
  auto warning_level = [](const std::vector<std::string> &arguments)
  {
    ms_cl_cmdlinet cmdline;
    parse(cmdline, arguments);
    return cmdline.warning_level();
  };

  const std::size_t all = ms_cl_cmdlinet::all_warnings;

  REQUIRE(warning_level({}) == 1);
  REQUIRE(warning_level({"/W4"}) == 4);
  REQUIRE(warning_level({"/W3", "/W4"}) == 4);
  REQUIRE(warning_level({"/W4", "/W3"}) == 3);
  REQUIRE(warning_level({"/W4", "/w"}) == 0);
  REQUIRE(warning_level({"/Wall"}) == all);
  REQUIRE(warning_level({"/Wall", "/W0"}) == 0);
  REQUIRE(warning_level({"/Wall", "/W3"}) == 3);
  REQUIRE(warning_level({"/W3", "/Wall"}) == all);
  REQUIRE(warning_level({"/W4", "/Wv:18"}) == 4);
  REQUIRE(warning_level({"/W4", "/WX"}) == 4);
  REQUIRE(warning_level({"/W4", "/wd4996"}) == 4);
  REQUIRE(warning_level({"/W4", "/w14996"}) == 4);
  REQUIRE(warning_level({"/W4", "/W9"}) == 4);
}
