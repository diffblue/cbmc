/*******************************************************************\

Module: Unit tests for miniBDD

Author: Diffblue Ltd.

\*******************************************************************/

/// \file
/// Unit tests for miniBDD

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/expanding_vector.h>
#include <util/format_expr.h>
#include <util/namespace.h>

#include <solvers/bdd/miniBDD/miniBDD.h>
#include <solvers/flattening/boolbv.h>
#include <solvers/prop/bdd_expr.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

class bdd_propt : public propt
{
public:
  mini_bdd_mgrt &mgr;

  explicit bdd_propt(mini_bdd_mgrt &_mgr)
    : propt(null_message_handler), mgr(_mgr)
  {
    // True and False
    bdd_map.push_back(mgr.False());
    bdd_map.push_back(mgr.True());
  }

  mini_bddt to_bdd(literalt a)
  {
    if(a.is_true())
      return mgr.True();
    if(a.is_false())
      return mgr.False();
    INVARIANT(a.var_no() < bdd_map.size(), "literal in map");
    mini_bddt bdd = bdd_map[a.var_no()];
    INVARIANT(bdd.is_initialized(), "initialized");
    if(a.sign())
      return !bdd;
    else
      return bdd;
  }

  literalt to_literal(const mini_bddt &bdd)
  {
    if(bdd.is_constant())
      return const_literal(bdd.is_true());
    std::size_t index = bdd.node_number();
    bdd_map[index] = bdd;
    return literalt(index, false);
  }

  literalt land(literalt a, literalt b) override
  {
    return to_literal(to_bdd(a) & to_bdd(b));
  }

  literalt lor(literalt, literalt) override
  {
    UNREACHABLE;
    return {};
  }

  literalt land(const bvt &bv) override
  {
    mini_bddt result = mgr.True();

    for(const auto &l : bv)
      result = result & to_bdd(l);

    return to_literal(result);
  }

  literalt lor(const bvt &bv) override
  {
    mini_bddt result = mgr.False();

    for(const auto &l : bv)
      result = result | to_bdd(l);

    return to_literal(result);
  }

  literalt lxor(literalt a, literalt b) override
  {
    return to_literal(to_bdd(a) ^ to_bdd(b));
  }

  literalt lxor(const bvt &) override
  {
    UNREACHABLE;
    return {};
  }

  literalt lnand(literalt, literalt) override
  {
    UNREACHABLE;
    return {};
  }

  literalt lnor(literalt, literalt) override
  {
    UNREACHABLE;
    return {};
  }

  literalt lequal(literalt a, literalt b) override
  {
    return to_literal(to_bdd(a) == to_bdd(b));
  }

  literalt limplies(literalt, literalt) override
  {
    UNREACHABLE;
    return {};
  }

  literalt lselect(literalt c, literalt t, literalt f) override
  {
    return to_literal((to_bdd(!c) | to_bdd(t)) & (to_bdd(c) | to_bdd(f)));
  }

  void lcnf(const bvt &) override
  {
    UNREACHABLE;
  }

  literalt new_variable() override
  {
    return to_literal(mgr.Var(""));
  }

  size_t no_variables() const override
  {
    return bdd_map.size();
  }

  std::string solver_text() const override
  {
    return "BDDs";
  }

  resultt do_prop_solve(const bvt &) override
  {
    UNREACHABLE;
    return {};
  }

  tvt l_get(literalt) const override
  {
    UNREACHABLE;
    return {};
  }

  expanding_vectort<mini_bddt> bdd_map;

  bool has_set_to() const override
  {
    return false;
  }
  bool cnf_handled_well() const override
  {
    return false;
  }

  void set_assignment(literalt, bool) override
  {
    UNIMPLEMENTED;
  }

  bool is_in_conflict(literalt) const override
  {
    UNREACHABLE;
    return false;
  }
};

SCENARIO("miniBDD", "[core][solver][miniBDD]")
{
  GIVEN("A bdd for x&!x")
  {
    mini_bdd_mgrt bdd_mgr;
    bdd_propt bdd_prop(bdd_mgr);
    prop_conv_solvert solver(bdd_prop, null_message_handler);

    symbol_exprt var("x", bool_typet());
    literalt result = solver.convert(and_exprt(var, not_exprt(var)));

    REQUIRE(result.is_false());
  }

  GIVEN("A bdd for x&!x==0")
  {
    mini_bdd_mgrt bdd_mgr;
    bdd_propt bdd_prop(bdd_mgr);
    boolbvt boolbv(empty_namespace, bdd_prop, null_message_handler);

    unsignedbv_typet type(2);
    symbol_exprt var("x", type);
    equal_exprt equality(
      bitand_exprt(var, bitnot_exprt(var)), from_integer(0, type));

    literalt result = boolbv.convert(equality);

    REQUIRE(result.is_true());
  }

  GIVEN("A bdd for x+x==1")
  {
    mini_bdd_mgrt bdd_mgr;
    bdd_propt bdd_prop(bdd_mgr);
    boolbvt boolbv(empty_namespace, bdd_prop, null_message_handler);

    unsignedbv_typet type(32);
    symbol_exprt var("x", type);
    equal_exprt equality(plus_exprt(var, var), from_integer(1, type));

    literalt result = boolbv.convert(equality);

    REQUIRE(result.is_false());
  }

  GIVEN("A bdd for x*y==y*x")
  {
    mini_bdd_mgrt bdd_mgr;
    bdd_propt bdd_prop(bdd_mgr);
    boolbvt boolbv(empty_namespace, bdd_prop, null_message_handler);

    unsignedbv_typet type(4);
    symbol_exprt var_x("x", type);
    symbol_exprt var_y("y", type);
    equal_exprt equality(mult_exprt(var_x, var_y), mult_exprt(var_y, var_x));

    literalt result = boolbv.convert(equality);

    REQUIRE(result.is_true());
  }

  GIVEN("A bdd for x*x==2")
  {
    mini_bdd_mgrt bdd_mgr;
    bdd_propt bdd_prop(bdd_mgr);
    boolbvt boolbv(empty_namespace, bdd_prop, null_message_handler);

    unsignedbv_typet type(8);
    symbol_exprt var_x("x", type);
    equal_exprt equality(mult_exprt(var_x, var_x), from_integer(2, type));

    literalt result = boolbv.convert(equality);

    REQUIRE(result.is_false());
  }

  GIVEN("A bdd for x*x==4")
  {
    mini_bdd_mgrt bdd_mgr;
    bdd_propt bdd_prop(bdd_mgr);
    boolbvt boolbv(empty_namespace, bdd_prop, null_message_handler);

    unsignedbv_typet type(8);
    symbol_exprt var_x("x", type);
    equal_exprt equality(mult_exprt(var_x, var_x), from_integer(4, type));

    literalt result = boolbv.convert(equality);

    REQUIRE(!result.is_constant());
  }

  GIVEN("A bdd for x&y")
  {
    mini_bdd_mgrt mgr;

    mini_bddt x_bdd = mgr.Var("x");
    mini_bddt y_bdd = mgr.Var("y");
    mini_bddt final_bdd = x_bdd & y_bdd;

    std::ostringstream oss;
    mgr.DumpDot(oss);

    const std::string dot_string =
      "digraph BDD {\n"
      "center = true;\n"
      "{ rank = same; { node [style=invis]; \"T\" };\n"
      "  { node [shape=box,fontsize=24]; \"0\"; }\n"
      "  { node [shape=box,fontsize=24]; \"1\"; }\n"
      "}\n"
      "\n"
      "{ rank=same; { node [shape=plaintext,fontname="
      "\"Times Italic\",fontsize=24] \" x \" }; \"2\"; \"4\"; }\n"
      "{ rank=same; { node [shape=plaintext,fontname="
      "\"Times Italic\",fontsize=24] \" y \" }; \"3\"; }\n"
      "\n"
      "{ edge [style = invis]; \" x \" -> \" y \" -> \"T\"; }\n"
      "\n"
      "\"2\" -> \"1\" [style=solid,arrowsize=\".75\"];\n"
      "\"2\" -> \"0\" [style=dashed,arrowsize=\".75\"];\n"
      "\n"
      "\"3\" -> \"1\" [style=solid,arrowsize=\".75\"];\n"
      "\"3\" -> \"0\" [style=dashed,arrowsize=\".75\"];\n"
      "\n"
      "\"4\" -> \"3\" [style=solid,arrowsize=\".75\"];\n"
      "\"4\" -> \"0\" [style=dashed,arrowsize=\".75\"];\n"
      "\n"
      "}\n";

    REQUIRE(oss.str() == dot_string);
  }

  GIVEN("A bdd for (a&b)|!a")
  {
    symbol_exprt a("a", bool_typet());
    symbol_exprt b("b", bool_typet());

    or_exprt o(and_exprt(a, b), not_exprt(a));

    {
      std::ostringstream oss;
      oss << format(o);
      REQUIRE(oss.str() == "(a ∧ b) ∨ ¬a");
    }

    bdd_exprt bdd_expr_converter;
    bddt t = bdd_expr_converter.from_expr(o);

    {
      std::ostringstream oss;
      oss << format(bdd_expr_converter.as_expr(t));
      REQUIRE(oss.str() == "¬a ∨ b");
    }
  }
}

SCENARIO("miniBDD restrict", "[core][solver][miniBDD]")
{
  GIVEN("A BDD for (x & y) | z")
  {
    mini_bdd_mgrt mgr;
    mini_bddt x = mgr.Var("x");
    mini_bddt y = mgr.Var("y");
    mini_bddt z = mgr.Var("z");
    mini_bddt f = (x & y) | z;

    // BDDs are canonical, hence node-number equality is semantic equality
    REQUIRE(restrict(f, x.var(), true).node_number() == (y | z).node_number());
    REQUIRE(restrict(f, x.var(), false).node_number() == z.node_number());
    REQUIRE(restrict(f, z.var(), true).is_true());
    REQUIRE(restrict(f, z.var(), false).node_number() == (x & y).node_number());
    REQUIRE(exists(f, y.var()).node_number() == (x | z).node_number());
    REQUIRE(substitute(f, z.var(), !x).node_number() == (y | !x).node_number());
  }

  GIVEN("A parity BDD, which has linear size but exponentially many paths")
  {
    mini_bdd_mgrt mgr;
    const std::size_t n = 64;
    std::vector<mini_bddt> vars;
    for(std::size_t i = 0; i < n; ++i)
      vars.push_back(mgr.Var("x" + std::to_string(i)));

    mini_bddt parity = mgr.False();
    mini_bddt parity_prefix = mgr.False();
    for(std::size_t i = 0; i < n; ++i)
    {
      parity = parity ^ vars[i];
      if(i + 1 < n)
        parity_prefix = parity;
    }

    // Without a computed table this would visit 2^63 paths.
    REQUIRE(
      restrict(parity, vars.back().var(), false).node_number() ==
      parity_prefix.node_number());
    REQUIRE(
      restrict(parity, vars.back().var(), true).node_number() ==
      (!parity_prefix).node_number());
    REQUIRE(exists(parity, vars.back().var()).is_true());
  }
}

/// \return The value of \p f for \p assignment, whose bit `i - 1` is the
///   value of the variable with index i
static bool evaluate(const mini_bddt &f, unsigned assignment)
{
  const mini_bddt *node = &f;
  while(!node->is_constant())
  {
    node =
      ((assignment >> (node->var() - 1)) & 1) ? &node->high() : &node->low();
  }
  return node->is_true();
}

SCENARIO("miniBDD unique table", "[core][solver][miniBDD]")
{
  GIVEN("A manager with three variables")
  {
    mini_bdd_mgrt mgr;
    mini_bddt a = mgr.Var("a");
    mini_bddt b = mgr.Var("b");
    mini_bddt c = mgr.Var("c");
    const std::size_t baseline = mgr.number_of_nodes();

    THEN("Equivalent functions share a node, and released nodes are freed")
    {
      // later rounds reuse the nodes that earlier rounds released
      for(int round = 0; round < 3; ++round)
      {
        mini_bddt f1 = (a & b) | c;
        mini_bddt f2 = !(!c & !(b & a));
        REQUIRE(f1.node_number() == f2.node_number());
      }
      REQUIRE(mgr.number_of_nodes() == baseline);
    }

    THEN("mk returns the node that exists for its arguments")
    {
      mini_bddt n1 = mgr.mk(a.var(), b, c);
      mini_bddt n2 = mgr.mk(a.var(), b, c);
      REQUIRE(n1.node_number() == n2.node_number());
    }

    THEN("A reused node is found under its new arguments only")
    {
      unsigned released;
      {
        mini_bddt f = a & b;
        released = f.node_number();
      }
      // the node of a & b, now free, is reused for a | c
      mini_bddt g = a | c;
      REQUIRE(g.node_number() == released);
      mini_bddt h = a & b;
      REQUIRE(h.node_number() != g.node_number());
      REQUIRE((a | c).node_number() == g.node_number());
      for(unsigned x = 0; x < 8; ++x)
      {
        REQUIRE(evaluate(g, x) == ((x & 1) || (x & 4)));
        REQUIRE(evaluate(h, x) == ((x & 1) && (x & 2)));
      }
    }
  }
}

SCENARIO("miniBDD apply terminal cases", "[core][solver][miniBDD]")
{
  GIVEN("A non-constant BDD and the two constants")
  {
    mini_bdd_mgrt mgr;
    mini_bddt a = mgr.Var("a");
    mini_bddt b = mgr.Var("b");
    mini_bddt c = mgr.Var("c");
    // f = (a & b) | c. Variable a is bit 0 of the assignment.
    mini_bddt f = (a & b) | c;
    const mini_bddt tru = mgr.True();
    const mini_bddt fal = mgr.False();

    THEN("Combining a BDD with itself reuses the existing nodes")
    {
      const std::size_t before = mgr.number_of_nodes();
      REQUIRE((f & f).node_number() == f.node_number());
      REQUIRE((f | f).node_number() == f.node_number());
      REQUIRE((f ^ f).is_false());
      REQUIRE((f == f).is_true());
      REQUIRE(mgr.number_of_nodes() == before);
    }

    THEN("Conjunction with a constant")
    {
      REQUIRE((f & fal).is_false());
      REQUIRE((fal & f).is_false());
      REQUIRE((f & tru).node_number() == f.node_number());
      REQUIRE((tru & f).node_number() == f.node_number());
    }

    THEN("Disjunction with a constant")
    {
      REQUIRE((f | tru).is_true());
      REQUIRE((tru | f).is_true());
      REQUIRE((f | fal).node_number() == f.node_number());
      REQUIRE((fal | f).node_number() == f.node_number());
    }

    THEN("Xor with false keeps the BDD and xor with true negates it")
    {
      REQUIRE((f ^ fal).node_number() == f.node_number());
      REQUIRE((fal ^ f).node_number() == f.node_number());
      REQUIRE((f ^ tru).node_number() == (!f).node_number());
      REQUIRE((tru ^ f).node_number() == (!f).node_number());
    }

    THEN("Equivalence with true keeps the BDD and with false negates it")
    {
      REQUIRE((f == tru).node_number() == f.node_number());
      REQUIRE((tru == f).node_number() == f.node_number());
      REQUIRE((f == fal).node_number() == (!f).node_number());
      REQUIRE((fal == f).node_number() == (!f).node_number());
    }

    THEN("Two constants combine as the operator says")
    {
      REQUIRE((tru & tru).is_true());
      REQUIRE((tru & fal).is_false());
      REQUIRE((fal & tru).is_false());
      REQUIRE((fal & fal).is_false());
      REQUIRE((tru | tru).is_true());
      REQUIRE((tru | fal).is_true());
      REQUIRE((fal | tru).is_true());
      REQUIRE((fal | fal).is_false());
      REQUIRE((tru ^ tru).is_false());
      REQUIRE((tru ^ fal).is_true());
      REQUIRE((fal ^ tru).is_true());
      REQUIRE((fal ^ fal).is_false());
      REQUIRE((tru == tru).is_true());
      REQUIRE((tru == fal).is_false());
      REQUIRE((fal == tru).is_false());
      REQUIRE((fal == fal).is_true());
    }

    THEN("A non-constant second argument is not treated as identical")
    {
      mini_bddt g = a | b;
      mini_bddt both = f & g;
      for(unsigned assignment = 0; assignment < 8; ++assignment)
      {
        const bool a_bit = assignment & 1;
        const bool b_bit = assignment & 2;
        const bool c_bit = assignment & 4;
        const bool f_bit = (a_bit && b_bit) || c_bit;
        const bool g_bit = a_bit || b_bit;
        REQUIRE(evaluate(f, assignment) == f_bit);
        REQUIRE(evaluate(g, assignment) == g_bit);
        REQUIRE(evaluate(both, assignment) == (f_bit && g_bit));
      }
      REQUIRE(both.node_number() != f.node_number());
      REQUIRE(both.node_number() != g.node_number());
    }
  }
}
