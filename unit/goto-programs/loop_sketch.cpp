/*******************************************************************\

Module: Unit tests for loop sketches

Author: Michael Tautschnig

\*******************************************************************/

#include <util/namespace.h>

#include <goto-programs/goto_model.h>
#include <goto-programs/loop_ids.h>
#include <goto-programs/loop_sketch.h>

#include <testing-utils/get_goto_model_from_c.h>
#include <testing-utils/use_catch.h>

/// A goto model of \p code with up-to-date location numbers.
static goto_modelt model_of(const std::string &code)
{
  goto_modelt goto_model = get_goto_model_from_c(code);
  goto_model.goto_functions.update();
  return goto_model;
}

static const goto_programt &main_body(const goto_modelt &goto_model)
{
  return goto_model.goto_functions.function_map.at("main").body;
}

/// Sketches of the real loops of function `main` in \p code.
static std::vector<std::uint64_t> sketches_of(const std::string &code)
{
  const goto_modelt goto_model = model_of(code);
  const namespacet ns{goto_model.symbol_table};
  std::vector<std::uint64_t> sketches;
  for(const auto &loop : real_loops(ns, main_body(goto_model)))
    sketches.push_back(loop_sketch(ns, main_body(goto_model), loop));
  return sketches;
}

static const char original[] = R"(
  int g;
  void f(int);
  int main()
  {
    int a[10];
    int sum = 0;
    for(int i = 0; i < 10; i++)
      sum += a[i];
    int j = 0;
    while(j < sum)
    {
      f(j);
      g += j;
      j++;
    }
    return sum;
  }
)";

SCENARIO("loop_sketch", "[core][goto-programs][loop_sketch]")
{
  const auto sketches = sketches_of(original);
  REQUIRE(sketches.size() == 2);
  REQUIRE(loop_sketch_similarity(sketches[0], sketches[0]) == 1.0);
  REQUIRE(loop_sketch_similarity(sketches[0], sketches[1]) < 0.5);

  GIVEN("Local variables renamed and constants changed")
  {
    const auto renamed = sketches_of(R"(
      int g;
      void f(int);
      int main()
      {
        int b[20];
        int total = 0;
        do { total++; } while(0);
        for(int k = 0; k < 20; k++)
          total += b[k];
        int m = 0;
        while(m < total)
        {
          f(m);
          g += m;
          m++;
        }
        return total;
      }
    )");

    THEN("The sketches do not change")
    {
      REQUIRE(renamed == sketches);
    }
  }

  GIVEN("A different function called")
  {
    const auto changed = sketches_of(R"(
      int g;
      void f(int);
      void h(int);
      int main()
      {
        int a[10];
        int sum = 0;
        for(int i = 0; i < 10; i++)
          sum += a[i];
        int j = 0;
        while(j < sum)
        {
          h(j);
          g += j;
          j++;
        }
        return sum;
      }
    )");

    THEN("Only the sketch of that loop changes, but it stays similar")
    {
      REQUIRE(changed[0] == sketches[0]);
      REQUIRE(changed[1] != sketches[1]);
      REQUIRE(loop_sketch_similarity(changed[1], sketches[1]) >= 0.5);
    }
  }
}

SCENARIO("resolve_real_loop_id", "[core][goto-programs][loop_sketch]")
{
  const auto sketches = sketches_of(original);

  GIVEN("A loop inserted between the two loops")
  {
    const goto_modelt goto_model = model_of(R"(
      int g;
      void f(int);
      int main()
      {
        int a[10];
        int sum = 0;
        for(int i = 0; i < 10; i++)
          sum += a[i];
        for(int k = 0; k < 3; k++)
          sum *= 2;
        int j = 0;
        while(j < sum)
        {
          f(j);
          g += j;
          j++;
        }
        return sum;
      }
    )");
    const namespacet ns{goto_model.symbol_table};
    const auto loops = real_loops(ns, main_body(goto_model));
    REQUIRE(loops.size() == 3);

    THEN("An ID with a sketch finds the loop that moved and warns")
    {
      const auto resolution = resolve_real_loop_id(
        ns, "main", main_body(goto_model), {1, sketches[1]});
      REQUIRE(resolution.loop == loops[2]);
      REQUIRE(resolution.warning.has_value());
      REQUIRE(
        resolution.warning->find(
          "moved; its current identifier is main.L-2-") != std::string::npos);
    }

    THEN("An ID with a sketch of a loop that did not move resolves silently")
    {
      const auto resolution = resolve_real_loop_id(
        ns, "main", main_body(goto_model), {0, sketches[0]});
      REQUIRE(resolution.loop == loops[0]);
      REQUIRE_FALSE(resolution.warning.has_value());
    }

    THEN("An ID without a sketch uses the index")
    {
      const auto resolution =
        resolve_real_loop_id(ns, "main", main_body(goto_model), {1, {}});
      REQUIRE(resolution.loop == loops[1]);
      REQUIRE_FALSE(resolution.warning.has_value());
    }
  }

  GIVEN("A copy of a loop inserted before it")
  {
    const goto_modelt goto_model = model_of(R"(
      int g;
      void f(int);
      int main()
      {
        int a[10];
        int sum = 0;
        for(int i = 0; i < 10; i++)
          sum += a[i];
        for(int i = 0; i < 10; i++)
          sum += a[i];
        int j = 0;
        while(j < sum)
        {
          f(j);
          g += j;
          j++;
        }
        return sum;
      }
    )");
    const namespacet ns{goto_model.symbol_table};
    const auto loops = real_loops(ns, main_body(goto_model));
    REQUIRE(loops.size() == 3);

    THEN("The ambiguous sketch makes resolution fall back to the index")
    {
      const auto resolution = resolve_real_loop_id(
        ns, "main", main_body(goto_model), {0, sketches[0]});
      REQUIRE(resolution.loop == loops[0]);
      REQUIRE(resolution.warning.has_value());
      REQUIRE(
        resolution.warning->find("no loop clearly matches") !=
        std::string::npos);
    }
  }
}
