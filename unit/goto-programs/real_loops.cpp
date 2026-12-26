/*******************************************************************\

Module: Unit tests for real-loop IDs

Author: Michael Tautschnig

\*******************************************************************/

#include <util/namespace.h>

#include <goto-programs/goto_model.h>
#include <goto-programs/loop_ids.h>

#include <testing-utils/get_goto_model_from_c.h>
#include <testing-utils/use_catch.h>

/// Line numbers of the real loops of function `main` in \p code.
static std::vector<std::string> real_loop_lines(const std::string &code)
{
  goto_modelt goto_model = get_goto_model_from_c(code);
  goto_model.goto_functions.update();
  const namespacet ns{goto_model.symbol_table};
  std::vector<std::string> lines;
  for(const auto &loop :
      real_loops(ns, goto_model.goto_functions.function_map.at("main").body))
  {
    lines.push_back(id2string(loop->source_location().get_line()));
  }
  return lines;
}

SCENARIO("real_loops", "[core][goto-programs][real_loops]")
{
  GIVEN("A function with pseudo-loops before, between and after loops")
  {
    const std::string code =
      "int main()\n"
      "{\n"
      "  int s = 0;\n"
      "  do { s++; } while(0);\n"
      "  for(int i = 0; i < 3; i++)\n"
      "    s++;\n"
      "  do { s++; } while(1 > 2);\n"
      "  while(s < 10)\n"
      "    s++;\n"
      "  do { s--; } while(s > 0);\n"
      "  do { s++; } while(0);\n"
      "  return s;\n"
      "}\n";

    THEN("Only loops whose condition is not constant false are real loops")
    {
      REQUIRE(
        real_loop_lines(code) == std::vector<std::string>{"5", "8", "10"});
    }
  }
}

SCENARIO("real-loop IDs", "[core][goto-programs][real_loops]")
{
  REQUIRE(real_loop_id("main", 3) == "main.L-3");
  REQUIRE(real_loop_id("main", 3, 0xff) == "main.L-3-00000000000000ff");

  const auto plain = parse_real_loop_id("L-12");
  REQUIRE(plain.has_value());
  REQUIRE(plain->index == 12);
  REQUIRE_FALSE(plain->sketch.has_value());

  const auto with_sketch = parse_real_loop_id("L-3-0123456789ABCdef");
  REQUIRE(with_sketch.has_value());
  REQUIRE(with_sketch->index == 3);
  REQUIRE(with_sketch->sketch == 0x0123456789abcdef);

  for(const char *invalid :
      {"L-",
       "L-x",
       "L--1",
       "L-1x",
       "L1",
       "1",
       "label",
       "L-3-",
       "L-3-0123",
       "L-3-0123456789abcdef0",
       "L-3-0123456789abcdeg"})
  {
    REQUIRE_FALSE(parse_real_loop_id(invalid).has_value());
  }
}
