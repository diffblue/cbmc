/*******************************************************************\

Module: Unit tests for cfg_dominators_templatet

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for cfg_dominators_templatet and its target_sett

#include <util/std_expr.h>

#include <analyses/cfg_dominators.h>
#include <testing-utils/use_catch.h>

#include <algorithm>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>

namespace
{
/// Kind of an instruction of a test program
enum class kindt
{
  SKIP,
  /// Unconditional jump
  GOTO,
  /// Conditional jump: falls through or jumps
  COND_GOTO,
  /// `ASSUME(false)`: no successor
  ASSUME_FALSE,
  /// No successor; must be the last instruction
  END_FUNCTION
};

/// One instruction of a test program
struct instruction_spect
{
  kindt kind;
  /// Index of the jump target (`GOTO` and `COND_GOTO` only)
  std::size_t target;
};

/// A goto program built from a list of \ref instruction_spect, together with
/// the successors of each instruction as computed from the list (and not by
/// \ref cfg_baset).
class test_programt
{
public:
  explicit test_programt(const std::vector<instruction_spect> &spec)
  {
    PRECONDITION(!spec.empty() && spec.back().kind == kindt::END_FUNCTION);

    // Create all instructions first so that jumps can refer to any of them.
    for(std::size_t i = 0; i < spec.size(); ++i)
      targets.push_back(program.add(goto_programt::make_skip()));

    // A name of its own: unit tests share one string table, and some tests
    // depend on the order in which common names such as "c" are interned.
    const symbol_exprt condition{"cfg_dominators_test_condition", bool_typet{}};
    for(std::size_t i = 0; i < spec.size(); ++i)
    {
      goto_programt::instructiont &instruction = *targets[i];
      std::set<std::size_t> succ;
      switch(spec[i].kind)
      {
      case kindt::SKIP:
        PRECONDITION(i + 1 < spec.size());
        succ.insert(i + 1);
        break;
      case kindt::GOTO:
        instruction = goto_programt::make_goto(targets.at(spec[i].target));
        succ.insert(spec[i].target);
        break;
      case kindt::COND_GOTO:
        PRECONDITION(i + 1 < spec.size());
        instruction =
          goto_programt::make_goto(targets.at(spec[i].target), condition);
        succ.insert(i + 1);
        succ.insert(spec[i].target);
        break;
      case kindt::ASSUME_FALSE:
        instruction = goto_programt::make_assumption(false_exprt{});
        break;
      case kindt::END_FUNCTION:
        PRECONDITION(i + 1 == spec.size());
        instruction = goto_programt::make_end_function();
        break;
      }
      successors.push_back(succ);
    }

    // Location numbers then are 0, 1, ... in program order.
    program.update();
  }

  goto_programt program;
  std::vector<goto_programt::targett> targets;
  std::vector<std::set<std::size_t>> successors;
};

/// \return A program of \p n `SKIP`s followed by `END_FUNCTION`.
std::vector<instruction_spect> straight_line(std::size_t n)
{
  std::vector<instruction_spect> spec(n, {kindt::SKIP, 0});
  spec.push_back({kindt::END_FUNCTION, 0});
  return spec;
}

std::string describe(const std::vector<instruction_spect> &spec)
{
  std::ostringstream out;
  for(std::size_t i = 0; i < spec.size(); ++i)
  {
    out << ' ' << i << ':';
    switch(spec[i].kind)
    {
    case kindt::SKIP:
      out << "SKIP";
      break;
    case kindt::GOTO:
      out << "GOTO->" << spec[i].target;
      break;
    case kindt::COND_GOTO:
      out << "IF->" << spec[i].target;
      break;
    case kindt::ASSUME_FALSE:
      out << "ASSUME(false)";
      break;
    case kindt::END_FUNCTION:
      out << "END";
      break;
    }
  }
  return out.str();
}

/// \return For each node, whether it is reachable from one of \p roots along
///   \p edges without visiting \p removed.
std::vector<bool> reachable(
  const std::vector<std::set<std::size_t>> &edges,
  const std::vector<std::size_t> &roots,
  std::size_t removed)
{
  std::vector<bool> result(edges.size(), false);
  std::vector<std::size_t> stack;
  for(const std::size_t r : roots)
  {
    if(r != removed && !result[r])
    {
      result[r] = true;
      stack.push_back(r);
    }
  }
  while(!stack.empty())
  {
    const std::size_t n = stack.back();
    stack.pop_back();
    for(const std::size_t s : edges[n])
    {
      if(s != removed && !result[s])
      {
        result[s] = true;
        stack.push_back(s);
      }
    }
  }
  return result;
}

/// Dominator sets by definition: `d` dominates `m` if and only if `m` is
/// reachable from \p roots, and `m` is `d` or `m` is no longer reachable once
/// `d` is removed. Unreachable nodes have empty sets.
std::vector<std::set<std::size_t>> brute_force_dominators(
  const std::vector<std::set<std::size_t>> &edges,
  const std::vector<std::size_t> &roots)
{
  const std::size_t n = edges.size();
  const auto all = reachable(edges, roots, n);
  std::vector<std::set<std::size_t>> result(n);
  for(std::size_t d = 0; d < n; ++d)
  {
    const auto without_d = reachable(edges, roots, d);
    for(std::size_t m = 0; m < n; ++m)
    {
      if(all[m] && (m == d || !without_d[m]))
        result[m].insert(d);
    }
  }
  return result;
}

std::vector<std::set<std::size_t>> expected_dominators(const test_programt &p)
{
  return brute_force_dominators(p.successors, {0});
}

/// Post-dominators are dominators of the reversed graph. Its roots are the
/// exits that cfg_dominators_templatet uses: the last instruction and every
/// instruction without successors or whose only successor is itself.
std::vector<std::set<std::size_t>>
expected_post_dominators(const test_programt &p)
{
  const std::size_t n = p.successors.size();
  std::vector<std::set<std::size_t>> predecessors(n);
  std::vector<std::size_t> exits{n - 1};
  for(std::size_t i = 0; i < n; ++i)
  {
    for(const std::size_t s : p.successors[i])
      predecessors[s].insert(i);
    const auto &succ = p.successors[i];
    if(i != n - 1 && (succ.empty() || succ == std::set<std::size_t>{i}))
      exits.push_back(i);
  }
  return brute_force_dominators(predecessors, exits);
}

/// Check every query of \p dominators against \p expected, the dominator set
/// of each instruction (by index) of \p p.
template <typename dominatorst>
void require_dominator_sets(
  const dominatorst &dominators,
  const test_programt &p,
  const std::vector<std::set<std::size_t>> &expected)
{
  const std::size_t n = p.targets.size();
  REQUIRE(expected.size() == n);
  for(std::size_t m = 0; m < n; ++m)
  {
    INFO("instruction " << m);
    const auto &node = dominators.get_node(p.targets[m]);
    REQUIRE(node.dominators.size() == expected[m].size());
    REQUIRE(node.dominators.empty() == expected[m].empty());
    REQUIRE(dominators.program_point_reachable(node) == !expected[m].empty());
    REQUIRE(
      dominators.program_point_reachable(p.targets[m]) == !expected[m].empty());

    std::vector<std::size_t> visited;
    node.dominators.for_each([&visited](const goto_programt::const_targett &d)
                             { visited.push_back(d->location_number); });
    std::sort(visited.begin(), visited.end());
    REQUIRE(
      visited ==
      std::vector<std::size_t>{expected[m].begin(), expected[m].end()});

    for(std::size_t d = 0; d < n; ++d)
    {
      INFO("candidate dominator " << d);
      const bool is_expected = expected[m].count(d) == 1;
      REQUIRE(node.dominators.count(p.targets[d]) == (is_expected ? 1 : 0));
      REQUIRE(dominators.dominates(p.targets[d], node) == is_expected);
      REQUIRE(dominators.dominates(p.targets[d], p.targets[m]) == is_expected);
    }
  }
}

/// Compute dominators and post-dominators of \p p and check them against
/// \p dom and \p post_dom, and against the brute-force definition.
void require_both(
  const test_programt &p,
  const std::vector<std::set<std::size_t>> &dom,
  const std::vector<std::set<std::size_t>> &post_dom)
{
  REQUIRE(expected_dominators(p) == dom);
  REQUIRE(expected_post_dominators(p) == post_dom);

  cfg_dominatorst dominators;
  dominators(p.program);
  require_dominator_sets(dominators, p, dom);

  cfg_post_dominatorst post_dominators;
  post_dominators(p.program);
  require_dominator_sets(post_dominators, p, post_dom);
}
} // namespace

TEST_CASE("cfg_dominators: diamond", "[core][analyses][cfg_dominators]")
{
  // 0: IF c GOTO 3
  // 1: SKIP
  // 2: GOTO 4
  // 3: SKIP
  // 4: SKIP
  // 5: END_FUNCTION
  const test_programt p{
    {{kindt::COND_GOTO, 3},
     {kindt::SKIP, 0},
     {kindt::GOTO, 4},
     {kindt::SKIP, 0},
     {kindt::SKIP, 0},
     {kindt::END_FUNCTION, 0}}};

  require_both(
    p,
    {{0}, {0, 1}, {0, 1, 2}, {0, 3}, {0, 4}, {0, 4, 5}},
    {{0, 4, 5}, {1, 2, 4, 5}, {2, 4, 5}, {3, 4, 5}, {4, 5}, {5}});

  SECTION("output is ordered by location number")
  {
    cfg_dominatorst dominators;
    dominators(p.program);
    std::ostringstream dom_out;
    dominators.output(dom_out);
    REQUIRE(
      dom_out.str() ==
      "0 dominated by 0\n"
      "1 dominated by 0, 1\n"
      "2 dominated by 0, 1, 2\n"
      "3 dominated by 0, 3\n"
      "4 dominated by 0, 4\n"
      "5 dominated by 0, 4, 5\n");

    cfg_post_dominatorst post_dominators;
    post_dominators(p.program);
    std::ostringstream post_dom_out;
    post_dom_out << post_dominators;
    REQUIRE(
      post_dom_out.str() ==
      "0 post-dominated by 0, 4, 5\n"
      "1 post-dominated by 1, 2, 4, 5\n"
      "2 post-dominated by 2, 4, 5\n"
      "3 post-dominated by 3, 4, 5\n"
      "4 post-dominated by 4, 5\n"
      "5 post-dominated by 5\n");
  }
}

TEST_CASE("cfg_dominators: loop", "[core][analyses][cfg_dominators]")
{
  // 0: SKIP
  // 1: IF c GOTO 4
  // 2: SKIP
  // 3: GOTO 1
  // 4: END_FUNCTION
  const test_programt p{
    {{kindt::SKIP, 0},
     {kindt::COND_GOTO, 4},
     {kindt::SKIP, 0},
     {kindt::GOTO, 1},
     {kindt::END_FUNCTION, 0}}};

  require_both(
    p,
    {{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 4}},
    {{0, 1, 4}, {1, 4}, {1, 2, 3, 4}, {1, 3, 4}, {4}});
}

TEST_CASE(
  "cfg_dominators: post-dominators with several exits",
  "[core][analyses][cfg_dominators]")
{
  // 0: SKIP
  // 1: IF c GOTO 4
  // 2: IF c GOTO 6
  // 3: GOTO 3          (self-loop: an exit for post-dominators)
  // 4: ASSUME(false)   (no successor: an exit for post-dominators)
  // 5: SKIP            (unreachable)
  // 6: END_FUNCTION
  // Without treating 3 and 4 as exits, 6 would post-dominate 1 and 2.
  const test_programt p{
    {{kindt::SKIP, 0},
     {kindt::COND_GOTO, 4},
     {kindt::COND_GOTO, 6},
     {kindt::GOTO, 3},
     {kindt::ASSUME_FALSE, 0},
     {kindt::SKIP, 0},
     {kindt::END_FUNCTION, 0}}};

  require_both(
    p,
    {{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 4}, {}, {0, 1, 2, 6}},
    {{0, 1}, {1}, {2}, {3}, {4}, {5, 6}, {6}});
}

TEST_CASE(
  "cfg_dominators: unreachable code",
  "[core][analyses][cfg_dominators]")
{
  // 0: IF c GOTO 4
  // 1: GOTO 3
  // 2: SKIP            (unreachable from the entry)
  // 3: GOTO 1          (1 and 3 form a cycle that never reaches an exit)
  // 4: END_FUNCTION
  const test_programt p{
    {{kindt::COND_GOTO, 4},
     {kindt::GOTO, 3},
     {kindt::SKIP, 0},
     {kindt::GOTO, 1},
     {kindt::END_FUNCTION, 0}}};

  require_both(
    p, {{0}, {0, 1}, {}, {0, 1, 3}, {0, 4}}, {{0, 4}, {}, {}, {}, {4}});
}

TEST_CASE(
  "cfg_dominators: straight-line code",
  "[core][analyses][cfg_dominators]")
{
  const std::size_t n = 200;
  const test_programt p{straight_line(n)};
  REQUIRE(p.targets.size() == n + 1);

  cfg_dominatorst dominators;
  dominators(p.program);
  cfg_post_dominatorst post_dominators;
  post_dominators(p.program);

  for(std::size_t i = 0; i <= n; ++i)
  {
    INFO("instruction " << i);
    REQUIRE(dominators.get_node(p.targets[i]).dominators.size() == i + 1);
    REQUIRE(
      post_dominators.get_node(p.targets[i]).dominators.size() == n + 1 - i);
    for(std::size_t j = 0; j <= n; ++j)
    {
      REQUIRE(dominators.dominates(p.targets[j], p.targets[i]) == (j <= i));
      REQUIRE(
        post_dominators.dominates(p.targets[j], p.targets[i]) == (j >= i));
    }
  }
}

TEST_CASE(
  "cfg_dominators: target_sett operations",
  "[core][analyses][cfg_dominators]")
{
  using target_sett = cfg_dominatorst::target_sett;

  const std::size_t n = 100;
  const test_programt p{straight_line(n - 1)};
  const std::vector<goto_programt::const_targett> t{
    p.targets.begin(), p.targets.end()};
  REQUIRE(t.size() == n);

  auto elements = [](const target_sett &s)
  {
    std::vector<std::size_t> result;
    s.for_each([&result](const goto_programt::const_targett &e)
               { result.push_back(e->location_number); });
    std::sort(result.begin(), result.end());
    return result;
  };

  SECTION("insert and count")
  {
    target_sett s;
    REQUIRE(s.empty());
    REQUIRE(s.size() == 0);
    REQUIRE(s.count(t[3]) == 0);
    s.insert(t[3]);
    s.insert(t[5]);
    s.insert(t[3]);
    REQUIRE_FALSE(s.empty());
    REQUIRE(s.size() == 2);
    REQUIRE(s.count(t[3]) == 1);
    REQUIRE(s.count(t[4]) == 0);
    REQUIRE(elements(s) == std::vector<std::size_t>{3, 5});
  }

  SECTION("intersect_with on sets built independently")
  {
    // Building the two sets separately (and in different orders) means they
    // share no trie nodes, so intersect_with must visit every element.
    target_sett all;
    for(std::size_t i = 0; i < n; ++i)
      all.insert(t[i]);
    target_sett even;
    for(std::size_t i = n; i-- > 0;)
    {
      if(i % 2 == 0)
        even.insert(t[i]);
    }
    REQUIRE(all.size() == n);
    REQUIRE(even.size() == n / 2);

    // Equal sets: nothing to remove.
    target_sett even_again;
    for(std::size_t i = 0; i < n; i += 2)
      even_again.insert(t[i]);
    REQUIRE_FALSE(even_again.intersect_with(even, t[0]));
    REQUIRE(even_again.size() == n / 2);

    // Removes the odd elements except `keep`.
    REQUIRE(all.intersect_with(even, t[1]));
    REQUIRE(all.size() == n / 2 + 1);
    for(std::size_t i = 0; i < n; ++i)
      REQUIRE(all.count(t[i]) == (i % 2 == 0 || i == 1 ? 1 : 0));

    // Only `keep` is not in `even`, so nothing is removed.
    REQUIRE_FALSE(all.intersect_with(even, t[1]));
    REQUIRE(all.size() == n / 2 + 1);

    // With another `keep`, the previous one goes.
    REQUIRE(all.intersect_with(even, t[0]));
    REQUIRE(all.size() == n / 2);
    REQUIRE(all.count(t[1]) == 0);

    // `keep` is retained, not added.
    target_sett small;
    small.insert(t[0]);
    small.insert(t[2]);
    target_sett other;
    other.insert(t[2]);
    REQUIRE(small.intersect_with(other, t[5]));
    REQUIRE(elements(small) == std::vector<std::size_t>{2});

    // Intersecting with the empty set leaves at most `keep`.
    REQUIRE(all.intersect_with(target_sett{}, t[4]));
    REQUIRE(elements(all) == std::vector<std::size_t>{4});
    REQUIRE_FALSE(all.intersect_with(target_sett{}, t[4]));
  }

  SECTION("intersect_with on a copy plus an insertion")
  {
    // base holds all but the last three elements.
    target_sett base;
    for(std::size_t i = 0; i + 3 < n; ++i)
      base.insert(t[i]);
    target_sett extended = base;
    extended.insert(t[n - 1]);
    REQUIRE(base.size() == n - 3);
    REQUIRE(extended.size() == n - 2);

    // base is a subset of extended.
    REQUIRE_FALSE(base.intersect_with(extended, t[0]));
    REQUIRE(base.size() == n - 3);

    // The only element of extended that base lacks is `keep`.
    REQUIRE_FALSE(extended.intersect_with(base, t[n - 1]));
    REQUIRE(extended.size() == n - 2);

    // Otherwise the inserted element is removed again.
    REQUIRE(extended.intersect_with(base, t[0]));
    REQUIRE(extended.size() == n - 3);
    REQUIRE(extended.count(t[n - 1]) == 0);
    REQUIRE(elements(extended) == elements(base));

    // A join point as in the dominator fixed point: a copy of one branch's set
    // plus the join itself, intersected with the other branch's set.
    target_sett left = base;
    left.insert(t[n - 3]);
    target_sett right = base;
    right.insert(t[n - 2]);
    target_sett join = left;
    join.insert(t[n - 1]);
    REQUIRE(join.intersect_with(right, t[n - 1]));
    REQUIRE_FALSE(join.intersect_with(left, t[n - 1]));
    std::vector<std::size_t> expected = elements(base);
    expected.push_back(n - 1);
    REQUIRE(elements(join) == expected);
    // The branches are unchanged.
    REQUIRE(left.size() == n - 2);
    REQUIRE(left.count(t[n - 3]) == 1);
    REQUIRE(right.size() == n - 2);
    REQUIRE(right.count(t[n - 2]) == 1);
  }
}

TEST_CASE(
  "cfg_dominators: random programs match the definition",
  "[core][analyses][cfg_dominators]")
{
  // The output of std::mt19937 is fully specified by the C++ standard (unlike
  // that of the distributions), so every platform tests the same programs.
  std::mt19937 rng{20260729};
  auto below = [&rng](std::size_t bound)
  { return static_cast<std::size_t>(rng() % bound); };

  for(std::size_t round = 0; round < 1000; ++round)
  {
    // 2 to 12 instructions, the last of which is END_FUNCTION
    const std::size_t n = 2 + below(11);
    std::vector<instruction_spect> spec;
    for(std::size_t i = 0; i + 1 < n; ++i)
    {
      const std::size_t r = below(20);
      if(r < 6)
        spec.push_back({kindt::SKIP, 0});
      else if(r < 12)
        spec.push_back({kindt::COND_GOTO, below(n)});
      else if(r < 16)
        spec.push_back({kindt::GOTO, below(n)});
      else if(r < 18)
        spec.push_back({kindt::ASSUME_FALSE, 0});
      else if(r < 19)
        spec.push_back({kindt::GOTO, i});
      else
        spec.push_back({kindt::COND_GOTO, i});
    }
    spec.push_back({kindt::END_FUNCTION, 0});

    INFO("program " << round << ":" << describe(spec));
    const test_programt p{spec};

    cfg_dominatorst dominators;
    dominators(p.program);
    require_dominator_sets(dominators, p, expected_dominators(p));

    cfg_post_dominatorst post_dominators;
    post_dominators(p.program);
    require_dominator_sets(post_dominators, p, expected_post_dominators(p));
  }
}
